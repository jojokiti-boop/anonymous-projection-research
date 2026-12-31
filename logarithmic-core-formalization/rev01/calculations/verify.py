#!/usr/bin/env python3
"""Independent exact replay of bands.json, Python 3.10+, standard library.
No generator import, floating-point comparison, random choices, or network.
Usage: python3 calculations/verify.py [optional/input.json]
See calculations/VERIFY.md for the mathematical scope of the checks.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import sys

DEFAULT = Path(__file__).resolve().parents[1] / "certificates" / "bands.json"

class Reject(ValueError):
    pass

def require(test, reason):
    if not test:
        raise Reject(reason)

def no_duplicates(pairs):
    result = {}
    for key, val in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = val
    return result

def integer_tuple(row, size):
    require(type(row) is list and len(row) == size and
            all(type(n) is int for n in row), "integer record format")

def root2(m, k):
    # Integer Newton method for floor(2^(m/k)), with both boundaries checked.
    power = 1 << m
    x = 1 << ((m+k-1)//k)
    while True:
        y = ((k-1)*x + power//x**(k-1)) // k
        if y >= x:
            break
        x = y
    require(x**k <= power < (x+1)**k, "integer root")
    return x

def first_even(k, m):
    N = max(16, (root2(m,k) | 1) + 1)
    require(N%2 == 0 and N**k > (1 << m)
            and (N == 16 or (N-2)**k <= (1 << m)), "first even label count")
    return N

def small_polynomial(k, m, N):
    # Coefficients of (1-u^N)^k / (1-u)^k by inclusion-exclusion.
    d = k - 1
    L = max(k*m, k*d*(N-1))
    P = [0]*(L+1)
    for i in range(m+1):
        P[k*i] = N**k * comb(m,i)
    total = 0
    for j in range(k*(N-1)+1):
        a = sum((-1)**h * comb(k,h) * comb(j-N*h+k-1,k-1)
                for h in range(j//N+1))
        require(a>0, "bounded compositions")
        P[d*j] -= a << m
        total += a
    require(total == N**k and sum(P)==0, "small polynomial normalization")
    return P

def chart(P, j, e):
    # Homogeneous chart [j/2^e, (j+1)/2^e]. Independent of subdivision order.
    # G(z) = 2^(eL) P((j+z)/2^e), obtained by Horner translation.
    L = len(P)-1
    if not j:
        G = [a << (e*(L-i)) for i,a in enumerate(P)]
    else:
        G = [P[L]]
        for i in range(L-1,-1,-1):
            G = [j*G[0]+(P[i] << (e*(L-i)))] + [
                a+j*b for a,b in zip(G,G[1:])] + [G[-1]]
    # (1+u)^L G(u/(1+u)). Each entry of G contributes a Pascal row.
    Q = [0]*(L+1)
    for i, c in enumerate(G):
        if not c:
            continue
        Q[i] += c
        for h in range(1,L-i+1):
            c = c*(L-i-h+1)//h
            Q[i+h] += c
    require(Q[0]==G[0] and Q[-1]==sum(G), "chart endpoints")
    return Q

def interval_proof(P, leaves):
    require(type(leaves) is list and len(leaves)>0, "empty subdivision")
    a,h = 0,0
    for leaf in leaves:
        integer_tuple(leaf,2)
        j,e = leaf
        require(0<=e<=100 and 0<=j<(1<<e), "interval domain")
        require((a<<e)==(j<<h), "gap, overlap, or unordered intervals")
        Q = chart(P,j,e)
        require(min(Q)>=0 and max(Q)>0, "chart lacks a positivity certificate")
        require((j==0 or Q[0]>0) and (j+1==1<<e or Q[-1]>0),
                "zero on interior join")
        a,h = j+1,e
    require(a==1<<h, "incomplete interval cover")

def small_case(k, N, row):
    require(type(row) is list and len(row)==4, "small format")
    integer_tuple(row[:2],2)
    m,v,kind,witness = row
    require(v==N and 0<=m<100 and (1<<m)<N**k<=1<<(m+1), "small band")
    P = small_polynomial(k,m,N)
    if kind=="negative":
        interval_proof(P,witness)
        return len(witness)
    require(kind=="positive","small polarity")
    integer_tuple(witness,2)
    l,e = witness
    require(0<e<=100 and 0<l<(1<<e), "positive witness not interior")
    h = 0
    for j,c in enumerate(reversed(P)):
        h = h*l + (c << (e*j))
    require(h<=0, "false positive sample")
    return 0

def stationary(k,m,j,e):
    # b^k times d(1+t^k)-m*t*(1-t^d) at t=j/b.
    d = k-1
    return d*((1<<(k*e))+j**k)-m*j*((1<<(d*e))-j**d)

def admissible(k,l,e):
    d = k-1
    require(0<l<l+1<1<<e and 2*(l+1)**d <= 1<<(e*d),
            "bracket outside 0<t and t^d<=1/2")

def check_band(k, row):
    integer_tuple(row,5)
    m,N,r,l,e = row
    require(4*k-1<=m<2000 and N>=16 and N%2==0 and
            (1<<m)<N**k<=1<<(m+1), "label count outside band")
    require(e in (10,18,30,46,64,96,128,180,256), "dyadic precision")
    require(r in (0,2,3,4,5,8,12,16,32) and r<=N, "invalid truncation")
    admissible(k,l,e)
    d = k-1
    require((m-d)**d > 2*(2*d)**d, "stationary polynomial sign at cut")
    require(stationary(k,m,l,e)>0>=stationary(k,m,l+1,e), "stationary bracket")
    # z = (1+t^k)/2 = ((2^(ek)+l^k)/2^(ek+1)) at the left endpoint.
    # Compute powers by squaring and scale by exact binary shifts.
    base = (1<<(k*e))+l**k
    v = 1
    n = m
    while n:
        if n&1:
            v *= base
        n >>= 1
        if n:
            base *= base
    if r==0:
        # Infinite upper bound. Use the increasing geometric factor at
        # the right and the decreasing normalization factor at the left.
        gap = (1<<(d*e))-(l+1)**d
        require((N*gap)**k * v > (1<<(m*(k*e+1)+k*d*e)), "infinite upper bound")
    else:
        # Truncated geometric lower bound. No quotient or division.
        u = l**d
        g = 1
        for j in range(1,r):
            g = (1<<(e*d*j))+u*g
        require((g**k << (m*(k*e+1))) >= ((N**k*v) << (k*e*d*(r-1))),
                "truncated lower bound")

def chain(k, records):
    require(type(records) is list and len(records)>0,"no large cases")
    count = empty = 0
    precision = Counter()
    def consume(m,N):
        nonlocal count
        require(count<len(records),"missing required band record")
        r = records[count]
        integer_tuple(r,5)
        require(r[:2]==[m,N],"missing, repeated, or out-of-order count")
        check_band(k,r)
        precision[r[4]] += 1
        count += 1
        return r[2]!=0
    for m in range(4*k-1,2000):
        N = first_even(k,m)
        if N**k > 1<<(m+1):
            empty += 1
            if count<len(records):
                integer_tuple(records[count],5)
                require(records[count][0]>m,"record in empty band")
            continue
        if not consume(m,N):
            continue
        end = N+2
        while end**k<=1<<(m+1):
            if not consume(m,end):
                break
            end += 2
        require(count==len(records),"trailing band records")
        return m,N,end-2,empty,precision
    raise Reject("no success before search cap")

def finite_derivative(k,m,N,j,e):
    # Evaluation by divide-and-conquer using the full finite series,
    # independently of the rational expression for the infinite series.
    d = k-1
    p = j**d
    shift = e*d
    @lru_cache(None)
    def moments(h):
        # Return p^h, G_h and M_h, both sums scaled by q^(h-1), q=2^shift.
        if h==1:
            return p,1,0
        a = h//2
        b = h-a
        pa,ga,ma = moments(a)
        pb,gb,mb = moments(b)
        return (pa*pb, (ga<<(shift*b))+pa*gb,
                (ma<<(shift*b))+pa*(mb+a*gb))
    _,g,M = moments(N)
    moments.cache_clear()
    return d*((1<<(k*e))+j**k)*M - m*j**k*g

def optimum(row, target):
    integer_tuple(row,5)
    k,m,N,l,e = row
    require([k,m,N]==list(target) and e==64,"wrong optimum target")
    admissible(k,l,e)
    require(finite_derivative(k,m,N,l,e)>0 and finite_derivative(k,m,N,l+1,e)<=0,
            "finite derivative bracket")

def large_tail():
    # On w in [1/2,1], check (1+w^2)^4 - G_16(w) > 0 except at 1.
    P = [-1]*16
    for i in range(5):
        P[2*i]+=comb(4,i)
    Q = chart(P,1,1)
    require(Q[0]>0 and min(Q)>=0 and Q[-1]==0,"large-domain base")
    return Q

def verify(data):
    require(type(data) is dict and set(data)=={'search','optima'},'top-level keys')
    search = data['search']
    require(type(search) is dict and set(search)==set(map(str,range(2,11))),
            "dimension coverage")
    print('Upper-domain chart at N=16:',large_tail(),flush=True)
    targets = []
    total = Counter()
    for k in range(2,11):
        dct = search[str(k)]
        require(type(dct) is dict and set(dct)=={'small','bands'},'per-dimension keys')
        sm = dct['small']
        require(type(sm) is list and len(sm)==7, 'small coverage')
        sizes = [small_case(k,N,row) for N,row in zip(range(2,16,2),sm)]
        successes = [(r[1]//2,r[0]) for r in sm if r[2]=='positive']
        m,N,end,empty,precision = chain(k,dct['bands'])
        targets.append((k,m,N))
        total.update({'small':len(sm),'small_pos':len(successes),'charts':sum(sizes),
                      'm_values':m-4*k+2,'empty':empty,'large':len(dct['bands']),
                      'large_pos':(end-N)//2+1})
        print(f'k={k}  small positive (n,m)={successes}  m={4*k-1}..{m}  '
              f'empty={empty}  n={N//2}..{end//2}  e counts={dict(sorted(precision.items()))}',
              flush=True)
    require(type(data['optima']) is list and len(data['optima'])==3,'optimum coverage')
    for o,t in zip(data['optima'],targets[:3]):
        optimum(o,t)
        print(f'Finite derivative {t}  numerator pair {o[3]},{o[3]+1} over 2^{o[4]}  signs +,nonpositive',flush=True)
    print('Totals',dict(sorted(total.items())),flush=True)

def controls(data):
    """Deliberately corrupt copies in memory. Never modify the input certificate."""
    rejected = []
    def expect(name,fn,*args):
        try:
            fn(*args)
        except Reject as ex:
            rejected.append(name)
            print(f'REJECT {name}: {ex}')
        else:
            raise RuntimeError(f'corruption accepted: {name}')
    small = data['search']['2']['small']
    bands = data['search']['2']['bands']
    pos = next(r for r in bands if r[2])
    neg = bands[-1]
    require(not neg[2], 'missing next-failure control')
    expect('missing initial row',chain,2,bands[1:])
    expect('duplicate initial row',chain,2,[bands[0]]+bands)
    expect('missing next failure',chain,2,bands[:-1])
    expect('extra after next failure',chain,2,bands+[neg])
    expect('even count shifted by two',chain,2,[[bands[0][0],bands[0][1]+2]+bands[0][2:]]+bands[1:])
    ten = data['search']['10']['bands']
    require(18**10>1<<41, 'empty control premise')
    expect('spurious row in empty m=40 band',chain,10,[ten[0],[40,18,0,1,10]]+ten[1:])
    expect('lower endpoint shifted',check_band,2,pos[:3]+[pos[3]+1,pos[4]])
    expect('upper endpoint past w=1/2',check_band,2,pos[:3]+[1<<(pos[4]-1),pos[4]])
    expect('false infinite upper claim',check_band,2,pos[:2]+[0]+pos[3:])
    expect('false truncated lower claim',check_band,2,neg[:2]+[2]+neg[3:])
    expect('truncation longer than label count',check_band,2,pos[:2]+[32]+pos[3:])
    expect('boolean exponent',check_band,2,pos[:-1]+[True])
    expect('small interval overlap',small_case,2,2,small[0][:3]+[small[0][3]*2])
    expect('small interval gap',small_case,2,2,small[0][:3]+[[[0,1]]])
    expect('false small negative',small_case,2,6,small[2][:2]+['negative',[[0,0]]])
    expect('false small positive',small_case,2,6,small[2][:2]+['positive',[1,40]])
    expect('excluded endpoint sample',small_case,2,6,small[2][:2]+['positive',[2,1]])
    opt = data['optima'][0]
    expect('finite derivative shifted',optimum,opt[:3]+[opt[3]+1,64],(2,9,24))
    expect('wrong optimum labels',optimum,[2,9,26]+opt[3:],(2,9,24))
    expect('duplicate JSON dimension',no_duplicates,[('2',{}),('2',{})])
    print('Tamper controls rejected:',len(rejected))

def main():
    require(len(sys.argv)<=2,'usage: verify.py [certificate.json]')
    path = Path(sys.argv[1]) if len(sys.argv)>1 else DEFAULT
    raw = path.read_bytes()
    data = json.loads(raw,object_pairs_hook=no_duplicates)
    print('Independent exact band replay. No generator imports.')
    print('Input bytes',len(raw),'SHA-256',sha256(raw).hexdigest())
    verify(data)
    controls(data)
    print('PASS all required checks',flush=True)

if __name__=='__main__':
    try:
        main()
    except Reject as ex:
        raise SystemExit('FAIL '+str(ex))
