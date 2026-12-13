"""The shared-label example, using exact integers and fractions.

No Bellman-Ford, dynamic programming, or numerical optimization.  Angles are
bracketed to two millionths of a degree. Run with Python >=3.9 (without -O).
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

def atan_bracket(x):
    assert 0 <= x <= Q(1,2)
    s = sum((-1)**k * x**(2*k+1) / (2*k+1) for k in range(20))
    return s, s + x**41 / 41

# Machin's identity.
a,b = atan_bracket(Q(1,5))
c,d = atan_bracket(Q(1,239))
pi_lo,pi_hi = 16*a-4*d, 16*b-4*c

def twice_atan_sqrt(x):
    # tan(theta / 2) = sqrt(jk/(i(i+j+k))). For x>1/2 use pi/4-atan((1-x)/(1+x)).
    def sqrt_range(x):
        m = 10**15
        n = isqrt(int(x*m*m))
        return Q(n,m), Q(n+1,m)
    def bounds(x):
        if x <= Q(1,2):
            return atan_bracket(x)
        elif x > 1:
            p,q = atan_bracket((x-1)/(x+1))
            return pi_lo/4+p, pi_hi/4+q
        p,q = atan_bracket((1-x)/(1+x))
        return pi_lo/4-q, pi_hi/4-p
    u,v = sqrt_range(x)
    t,w = bounds(u)[0],bounds(v)[1]
    # Store lower endpoint in millionths of a degree. All bounds are rational.
    l = int(360*10**6*t/pi_hi)
    assert 360*10**6*w < (l+2)*pi_lo
    return l

def angle(i,j,k):
    return twice_atan_sqrt(Q(j*k,i*(i+j+k)))

folder = Path(__file__).resolve().parent / 'data'
rows = [list(map(int, line.split())) for line in (folder/'fees.txt').read_text().splitlines()]
V = rows[0]
transfers = [v for row in rows[3:] for v in row]
assert len(transfers)==3**8 and min(transfers[:3**7])==-8347
assert V == [538,-1232,-1852,-1530,-4971,-8942]
profile = list(map(int,(folder/'geometry.txt').read_text().splitlines()[2].split()))
assert profile[:2]==[10,5044]
S=100000
budget = 2*profile[1]-1  # epsilon * h in units 1/S
def transfer(*radii):
    pos=0
    for r in radii:
        pos=3*pos+r-1
    return transfers[pos]
def share(w,u):
    n=len(w)
    parts=[]
    for z in range(n):
        pair=10*min(w[z],w[(z+1)%n])+max(w[z],w[(z+1)%n])
        v=V[[11,12,13,22,23,33].index(pair)]
        t=transfer(1,w[z],w[z-1],w[(z+1)%n],w[z-2],w[(z+2)%n],u[z-1],u[z])
        parts.append((v,t))
    return sum(x+y for x,y in parts)
assert share((2,3,2,3),(3,3,3,3))==0
assert share((2,2,3,3),(3,3,3,3))==-2078

# a=acos(1/4), b=acos(-1/8), c=acos(21/40).
# All angles here are in microdegrees. The three upper bounds are lower+2.
a=angle(1,1,3)
b=angle(1,3,3)
c=twice_atan_sqrt(Q(19,61))
t=60000000
assert 2*t+2*(a+2)<6*t and t+4*a>6*t
assert Q(c,180000000)*pi_lo>Q(52,100)
g0,g1=2*(t-c-2),2*(t-c)
assert 0<g0<=g1
def split(label,w,lo,hi):
    assert hi>=lo>g1
    low,high=[],[]
    for v in product((1,2,3),repeat=(len(w)-2 if label=='E' else len(w)-1)):
        u=(3,*v,3) if label=='E' else (1,*v)
        loss=max(0,-share(w,u))
        if label=='E':
            tags=((w[-3],u[-2]),(w[3],u[1]))
        else:
            tags=((u[-1],w[-2]),(u[1],w[3%len(w)]))
        low.append((Q(loss*g0,hi),u,tags))
        high.append((Q(loss*g1,lo),u,tags))
    print(label,w,len(high),'cases')
    return high
# Endpoints of degree >=6. Bound holds at n=6 and for increments in n.
assert (6*17289-33140)*g1 < 3794*4*(a-t)
assert 17289*g1 < 3794*t
e = split('E',(1,1,3,3,1),2*a+b-4*t,2*(a+2)+(b+2)-4*t)
o3= split('O',(1,1,3),5*t-2*(a+2),5*t-2*a)
o4= split('O',(1,1,3,3),5*t-2*(a+2)-(b+2),5*t-2*a-b)
good=((3,1),(3,1))
assert max(e)[0]<4491
assert max(q for q,u,tags in e if tags!=good)<3959
assert max(o3+o4)[0]<812
assert max(q for q,u,tags in o3+o4 if tags==good)<40
assert 3959+4491+2*812==10074<budget
assert 2*4491+2*40==9062<budget

# The obstruction without compatibility. Keep just one attainable algebraic
# value for each isolated word. No geometric realizability is presumed.
assert share((1,1,3,3,1),(3,1,1,1,3))==-11070
assert share((1,1,3,3),(1,2,1,2))==-12590
raw = 2*(Q(11070*g0,2*(a+2)+(b+2)-4*t)+Q(12590*g0,5*t-2*a-b))
assert raw>10602>2*profile[1]
print('without matching, sum > 0.10602')
assert budget==10087
print('with matching, sum < 0.10074, budget 0.10087')
print('PASS 63 cases and an analytic tail bound')
