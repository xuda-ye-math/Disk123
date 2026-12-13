"""Exact polynomial proof of the angle floors in the entire supported region.
Only integer and rational operations. Specialize to the weights (i+1)^2."""
from itertools import product
from math import factorial
from fractions import Fraction

floors = ((520,520,520,870,960,1130),(335,335,335,720,760,960),(250,250,250,580,630,840))
costab = ((8678,8678,8678,6448,5735,4266),(9444,9444,9444,7518,7248,5735),(9689,9689,9689,8364,8080,6674))
weights = ((25,25,25,12,7,7),(25,25,25,10,0,6),(25,25,25,5,0,6))

def coeff(f, ranges):
    """All tensor-product Bernstein coefficients for degrees at most two."""
    if not ranges:
        yield f()
        return
    l, u = ranges[0]
    samples = [coeff(lambda *xs, v=v: f(v,*xs), ranges[1:]) for v in (l,(l+u)/2,u)]
    for a, b, c in zip(*samples):
        yield a
        yield 2*b - (a+c)/2
        yield c

def check(i,j,k):
    n = (1,2,3,4,6,9).index(j*k)
    f = Fraction(floors[i-1][n],1000)
    c = Fraction(costab[i-1][n],10000)
    lam = Fraction(weights[i-1][n],100)
    if not (0 < c <= sum((-1)**p*f**(2*p)/factorial(2*p) for p in range(6))):
        raise ValueError('cosine bound',i,j,k)
    l, m, r = i+j, j+k, i+k
    if not (l*l+r*r-m*m <= 2*c*l*r):
        raise ValueError('tight cosine',i,j,k)
    def plain(x,z,Y):
        return x*x + z*z - 2*c*x*z <= Y
    if not all(plain(x,z,m*m+7) for x,z in product((l,l+2),(r,r+2))):
        raise ValueError('large opposite side',i,j,k)
    u, v = l,r
    if (i,j,k) == (1,3,3):
        if not all(plain(x,z,36) for x,z in product((4,5),(4,6))):
            raise ValueError('extra corner')
        u = v = 5
    def polynomial(X,Y,Z):
        s = 1
        a,b,d = (i+s)**2,(j+s)**2,(k+s)**2
        p,q,t = a+b-X,a+d-Z,b+d-Y
        G = 4*a*b*d+p*q*t-a*t*t-b*q*q-d*p*p
        return 4*c*c*X*Z-(X+Z-Y)**2-lam*G
    box = [(u*u,(l+2)**2),(m*m,m*m+7),(v*v,(r+2)**2)]
    values = list(coeff(polynomial,[(Fraction(x),Fraction(y)) for x,y in box]))
    if len(values) != 27 or min(values)<0:
        raise ValueError('negative coefficient',i,j,k,min(values))
    return min(values)

if __name__ == '__main__':
    cases = {r:check(*r) for r in product((1,2,3),repeat=3)}
    for r in cases:
        if r[1]<=r[2]:
            print(''.join(map(str,r)),cases[r])
    print('PASS 27 ordered triples, 729 Bernstein coefficients, minimum',min(cases.values()))
