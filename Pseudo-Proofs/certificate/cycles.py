"""The near-zero defect bound by exact angle counts and graph potentials."""
from itertools import product
from local import F, ROOT, R, PAIRS, SCALE, PI_LO, PI_HI, cosine_poly, counts, V

# One unit is a microradian. Each number is verified below.
ANGLE = (
    (1047197,1230959,1318116,1459455,1570796,1696124),
    (679673,841068,927295,1047197,1159279,1287002),
    (505360,643501,722734,823033,927295,1047197))
REPLACEMENT = ({11:538,23:-4971},{13:1645,22:2166,33:0},{12:3326,23:0,33:4627})
fees = (ROOT / 'fees.txt').read_text().splitlines()
W = dict(zip(product(R,repeat=8),map(int,' '.join(fees[3:]).split()),strict=True))
pair = lambda j,k: 10*min(j,k)+max(j,k)
pair_ids = [pair(j,k) for j,k in PAIRS]

def potential(i, rep):
    edges = []
    for j,k,l,a,b,c,d in product(R, repeat=7):
        if all(q in rep for q in (pair(a,k),pair(k,j),pair(j,l),pair(l,b))):
            price = rep[pair(j,l)] + W[i,j,k,l,a,b,c,d]
            edges.append(((a,k,j,l,c),(k,j,l,b,d),price))
    rho = dict.fromkeys(product(R, repeat=5),0)
    for _ in range(243):
        changed = False
        for u,v,h in edges:
            if rho[v] > rho[u]+h:
                rho[v] = rho[u]+h
                changed = True
        if not changed: break
    assert all(rho[v]-rho[u] <= h for u,v,h in edges)
    return len(edges)

def check(i, cap):
    lower = ANGLE[i-1]
    rep = REPLACEMENT[i-1]
    for (j,k),b in zip(PAIRS, lower):
        c = 1-F(2*j*k,(i+j)*(i+k))
        assert 0 <= b < 2*SCALE
        assert cosine_poly(F(b,SCALE),9) >= c >= cosine_poly(F(b+1,SCALE),8)
    lo = 2*SCALE*PI_LO - F(1,10)
    hi = 2*SCALE*PI_HI + F(1,10)
    assert (cap+1)*min(lower) > hi
    kept = []
    for v in counts(6,cap):
        a = sum(n*b for n,b in zip(v,lower))
        if a > hi or a+sum(v) < lo: continue
        kept.append(v)
        assert all(not n or p in rep for n,p in zip(v,pair_ids))
        if i==2: assert v[2]==2*v[5]
        if i==3: assert v[1]==v[4]
        assert sum(n*e for n,e in zip(v,V[i-1])) == sum(n*rep.get(p,0) for n,p in zip(v,pair_ids))
    assert kept
    arcs=potential(i,rep)
    assert arcs==(27,126,261)[i-1]
    print('PASS near-zero balance: center',i,'arcs',arcs,'counts',kept)

if __name__ == '__main__':
    for i,cap in zip(R,(6,9,12)): check(i,cap)
