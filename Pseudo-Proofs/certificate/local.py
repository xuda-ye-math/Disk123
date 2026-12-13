"""Exact checks of the short-range bound, allocation and near-contact counts.
Python >= 3.10. The large subdivisions and cyclic words have separate checks.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")
ROOT = Path(__file__).resolve().parent / 'data'
R = (1, 2, 3)
T = list(product(R, repeat=3))
PAIRS = list(combinations_with_replacement(R, 2))
V = [list(map(int, line.split())) for line in (ROOT / 'fees.txt').read_text().splitlines()[:3]]
PROFILE = [list(map(int, line.split())) for line in (ROOT / 'geometry.txt').read_text().splitlines()[:13]]
COL = {j*k: p for p,(j,k) in enumerate(PAIRS)}
SCALE = 10**6

def atan(q):
    # The next omitted term is positive.
    n = 10
    t = sum((-1)**k*q**(2*k+1)/(2*k+1) for k in range(n))
    return t, t+q**(2*n+1)/(2*n+1)
u,v = atan(F(1,5))
w,t = atan(F(1,239))
assert 3141592 < SCALE*(16*u-4*t) < SCALE*(16*v-4*w) < 3141593
PI_LO,PI_HI = F(3141592,SCALE), F(3141593,SCALE)
assert 125663 < 40000*PI_LO < 40000*PI_HI < 125664

def cosine_poly(t, m):
    """Taylor polynomial through degree 2m, even m for an upper bound."""
    return sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(m+1))

def upper_gap(a,b,n,m):
    """Sign of cos_{2m}(n/SCALE) - a/b for b>0, after clearing denominators."""
    z = b
    for j in range(m,0,-1):
        z = b*factorial(2*m)//factorial(2*j-2)*SCALE**(2*(m-j+1)) - n*n*z
    return z-a*factorial(2*m)*SCALE**(2*m)

@lru_cache(maxsize=None)
def angles(x,y,z):
    """Bounds for the angle opposite y, in radians. Integer side inputs."""
    a,b = x*x+z*z-y*y, 2*x*z
    assert -b < a < b and b>0
    l,r = 0,2*SCALE
    while r-l>1:
        n = (l+r)//2
        if upper_gap(a,b,n,6) <= 0:
            r=n
        else:
            l=n
    while upper_gap(a,b,l,7)<0:
        l-=1
    # The two exact inequalities suffice regardless of how l and r were found.
    assert 0<=l<=r<=2*SCALE
    assert cosine_poly(F(l,SCALE),7) >= F(a,b) >= cosine_poly(F(r,SCALE),6)
    return F(l,SCALE), F(r,SCALE)

def energy(k,i,j,n):
    """Stretch edge ij by n/20 and bound D A minus the three sector areas."""
    x,y,z = 20*(i+j)+n, 20*(j+k), 20*(i+k)
    h = (x+y+z)*(-x+y+z)*(x-y+z)*(x+y-z)
    a = isqrt(h*(SCALE//1600)**2)
    assert 1600**2*a*a <= h*SCALE**2 < 1600**2*(a+1)**2
    sector = [F(0),F(0)]
    for radius,sides in [(k,(y,x,z)), (i,(x,y,z)), (j,(x,z,y))]:
        for m,ang in enumerate(angles(*sides)):
            sector[m] += F(radius**2,2)*ang
    return (7*PI_LO*a/(24*SCALE)-sector[1],
            7*PI_HI*(a+1)/(24*SCALE)-sector[0])

def allocation():
    margins = []
    for k,i,j in combinations_with_replacement(R,3):
        vertices = [(k,i,j),(i,j,k),(j,k,i)]
        constant = sum(V[p-1][COL[q*r]] for p,q,r in vertices)
        coeff = sum((1 if q*r==3 else -2 if q*r==9 else 0) for p,q,r in vertices if p==2)
        if (k,i,j) in {(1,2,3),(2,3,3)}:
            # Use E0(123) = X and E0(233) = -2X exactly.
            assert constant == 0 and coeff == (1 if k==1 else -2)
        else:
            assert coeff == 0
            m = energy(k,i,j,0)[0]-F(constant,100000)
            assert m >= F(1,10000), (k,i,j,m)
            margins.append(m)
            if (k,i,j) not in {(1,1,3),(1,3,3)}:
                assert constant>=0
    assert len(margins)==8
    print('PASS corner shares: 2 exact cancellations, 8 positive margins >=',min(margins))
    W = dict(zip(product(R,repeat=8),map(int,' '.join(
        (ROOT / 'fees.txt').read_text().splitlines()[3:]).split()),strict=True))
    for key,amount in W.items():
        i,j,k,l,a,b,c,d = key
        assert amount == W[i,j,l,k,b,a,d,c] == -W[j,i,k,l,c,d,a,b]
    print('PASS transfers: both transfer identities for',len(W),'labels')

def curvature():
    mixed, pure, first = [], [], []
    for k,i,j in T:
        U,V,Z = (i+j)**2,(j+k)**2,(k+i)**2
        assert (i+j+F(3,5))**2-U <= 8
        for D in [F(9,10),F(1)]:
            assert D*Z > abs(k*k-i*i)
            for z in (Z, (k+i+F(3,5))**2):
                mixed.append(D*z*(U+V-z)+(k*k-i*i)*(U-V)+(i*i+k*k-2*j*j)*z)
            def polynomial(t):
                u = U+t
                A2 = F(4*V*Z-(V+Z-u)**2,16)
                N = D*u*(V+Z-u)+(i*i+j*j-2*k*k)*u+(i*i-j*j)*(V-Z)
                dN = D*(V+Z-2*u)+(i*i+j*j-2*k*k)
                return 2*(8*A2*(2*u*dN-N)-N*u*(V+Z-u))-D*t**4
            # The leading quartic coefficient of twice the pure bracket is D.
            p = polynomial
            c0 = p(0)
            c2 = (p(1)+p(-1))/2-c0
            c3 = (p(2)-p(-2)-2*(p(1)-p(-1)))/12
            c1 = (p(1)-p(-1))/2-c3
            assert all(p(t)==c0+c1*t+c2*t*t+c3*t**3 for t in range(5))
            pure += [c0,c1,c2+64,c2+64+8*c3]
        # Also check gaps up to 1/10. Group the terms in u=x^2.
        X1,Y1,Z1 = [(r+F(1,10))**2 for r in (i+j,j+k,i+k)]
        d = V+Z-X1
        e = min(d,F(9,10)*d)+i*i+j*j-2*k*k
        first.append(min(e*U,e*X1)+min((i*i-j*j)*(V-Z1),(i*i-j*j)*(Y1-Z)))
    assert min(mixed)>7 and max(pure)<0 and min(first)>=12
    print('PASS short sides: mixed minimum',min(mixed),'pure maximum',max(pure))
    print('PASS small gaps: first-derivative numerator >=',min(first))

def nodes():
    assert len(PROFILE)==13 and all(row[0]==n*5 and len(row)==25
                                   for n,row in enumerate(PROFILE))
    assert all(v==0 for row in PROFILE for v in row[-6:])
    assert all(v==0 for v in PROFILE[0])
    margins=[]
    for k,i,j in T:
        hi = energy(k,i,j,0)[1]
        for n in range(1,13):
            value = F(PROFILE[n][3*COL[i*j]+k],100000)
            m = energy(k,i,j,n)[0]-hi-value
            assert m>=0,(k,i,j,n,m)
            margins.append(m)
    assert len(margins)==324
    print('PASS short sides: 324 positive knots, margin >=',min(margins))

LOW = [[20932,24607,26350,29177,31404,33911],
       [13588,16816,18540,20938,23179,25734]]
HIGH = [[20956,24630,26373,29199,31425,33931],
        [13601,16829,18553,20950,23192,25746]]

def near_angle(i,j,k,l,h):
    x,y,z = i+j,j+k,k+i
    q = F(x*x+z*z-y*y,2*x*z)
    assert -1<=q<=1 and x-q*z>=0 and z-q*x>=0
    u = F(1,1000)
    a = q-(2*y*u+u*u)/(2*x*z)
    b = q+(2*(1-q)*(x+z)*u+4*u*u)/(2*x*z)
    assert 0<=l<=h<=40000
    assert cosine_poly(F(l,20000),7) >= b >= a >= cosine_poly(F(h,20000),6)

def counts(n,budget):
    if n==0:
        yield ()
        return
    for digit in range(budget+1):
        for tail in counts(n-1,budget-digit):
            yield (digit,)+tail

def near():
    for i,cap in [(1,6),(2,9)]:
        lo,hi = LOW[i-1],HIGH[i-1]
        for (j,k),a,b in zip(PAIRS,lo,hi):
            near_angle(i,j,k,a,b)
        assert min(lo)*(cap+1)>125663
        candidates=list(counts(6,cap))
        assert len(candidates)==(924 if i==1 else 5005)
        kept=[]
        for v in candidates:
            if sum(a*n for a,n in zip(lo,v))<=125663 and sum(a*n for a,n in zip(hi,v))>=125664:
                assert (v[2]==v[5]==0 if i==1 else v[2]==2*v[5])
                kept.append(v)
        print('PASS small gaps: centre',i,'tested',len(candidates),'survivors',kept)
    near_angle(3,1,2,12845,12895)
    near_angle(3,2,3,18525,18570)
    # For types 123 and 233, only their counts are needed. At radius 1 the
    # second count is zero. Every possible angle lies in the indicated bands.
    for i,(l,h,a,b) in enumerate([(31404,31425,0,0),(18540,18553,25734,25746),
                                  (12845,12895,18525,18570)],1):
        good = [(x,y) for x,y in counts(2,10) if (i!=1 or y==0)
                and l*x+a*y <= 125663 and h*x+b*y >= 125664]
        assert l*11>125663 and (i==1 or a*11>125663)
        assert good == [(4,2*(i-1))]
        print('PASS near contacts: centre',i,'possible (123,233) counts',good)

if __name__ == '__main__':
    allocation()
    curvature()
    nodes()
    near()
