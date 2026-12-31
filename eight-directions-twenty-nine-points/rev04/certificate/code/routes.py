"""Profile keys and dependency accounting. No geometric realizability test.
Run with --emit in an isolated copy to regenerate the three derived CSV files.
An unflagged run checks the byte strings in place without writing.
"""
import csv,sys,io
from pathlib import Path
from collections import Counter
from itertools import combinations
from math import isqrt
from hashlib import sha256
if sys.argv[1:] not in ([],['--emit']):raise SystemExit('use no options or --emit')
if not __debug__:raise SystemExit("require assertions")
root=Path(__file__).resolve().parents[1]
def emit(name,rows):
 b=io.StringIO()
 csv.writer(b,lineterminator='\n').writerows(rows)
 p=root/'data'/(name+'.csv')
 if sys.argv[1:]==['--emit']:p.write_bytes(b.getvalue().encode())
 assert p.read_bytes()==b.getvalue().encode()

def load(name):return list(csv.DictReader((root/'data'/(name+'.csv')).read_text(encoding="utf-8-sig").splitlines()))
reg,res=load("bridge"),load("focus29")
assert sha256((root/'data/focus29.csv').read_bytes()).hexdigest()=="994f9a2f80cbe71ed09f6b0c550f64d7969097bb5cfa0c65670a97f165d48be7"
def key(x):
 d,r,s,u=map(int,[x[a] for a in ('d','R','S','sigma')])
 p=tuple(int(x['r'+str(i)]) for i in range(1,9))
 return d,r,s,u,p
ids={key(x):i for i,x in enumerate(res,1)}
U={key(x):x['profile_group'] for x in reg if x['N']=='29'}
assert len(ids)==len(res)==213 and len(U)==2533
def cap(r,d):return 0 if r<=12 and d==2 else (1 if r<=16 else 2)
def test(n,k):
 d,r,s,u,p=k
 assert d in (2,3) and 6<=r<=(16 if n==27 else 18)
 assert p==tuple(sorted(p)) and 1<=p[0]<=p[-1]<r and sum(p)==s==3*r-8+u
 assert -2<=u<=cap(r,d) and 4*r-isqrt(2*(n-8)*r)<=s<=r+sum(i.bit_count() for i in range(r))
 assert all(r+1-n//2<=x+y<=r for x,y in combinations(p,2))
 assert sum(max(0,r-2*x)**2 for x in p)*(n-8)+(8*r-2*s)**2<=n*r*(n-8)
def route(n,k):
 d,r,s,u,p=k
 if p[0]<r+1-n//2:return 'individual'
 if r>=17 and p[0]==r-13:
  assert n>=28
  return 'matched28' if n==28 else 'matched29'
 if r==18:assert u==2 and p==(6,)*8
 a=3*(r+1-p[0])-p[1]
 b=4*(r+1-p[0])-2*p[1]
 if d==3:
  if u==-2:
   assert n==29 and U[k]=='projected-deficit'
   return 'L-lift+projectors'
  if r>=14:assert p[-2]<8+u
  if u==-1:assert p[-2]<=(4 if r<=11 else 5 if r<=14 else 6)
  return 'lift-ordinary'
 if u==-2 and r<=12:
  assert n==29 and U[k]=='planar-deficit'
  return 'L-low+projectors'
 if r<=8:return 'tiny'
 if r==9:
  assert u in (-1,0)
  return 'fixed9' if u==0 else 'planes9'
 if r<=12:
  assert u in (-1,0) and b>29
  return 'five-moving' if u==-1 else 'five-fixed'
 if u>=1:
  if r<=14:assert s<36
  if 15<=r<=17 and u==1:assert 6+max(0,4-(42-s+r-13))<r-8
  return 'positive'
 assert r<=17 and -2<=u<=0
 if u==-1:assert p[-1]<=7 and p[-2]<=6
 if u==-2:assert r in (13,14)
 if r in (15,16) and p[-1]>=8 and p[0]>=4:
  assert u==0 and p.count(4)>=3 and p.count(4)>10-(r-7)-u
 if a>n:return 'H-fourth+strict'
 assert n==a==29
 if r==13:
  assert p==(3,)+(4,)*7
  return 'equality13'
 assert r==14 and p[:2]==(4,4)
 return 'equality14'

# Each row of dag is an implication scope, not an executable geometry oracle.
dag="""Array||1|ordinary|Cancel and choose one least failure, use true rational kernels
Pencil|Array|1|ordinary|Full independent solution parameters and fresh span
Cap|Pencil|1|ordinary|All rational subspaces, arbitrary bases and greedy lower ideals
Gram|Cap|1|ordinary|T2, whitening and centered inequalities, use actual n or upper N
Layers|Cap Gram|2|mixed|Auxiliary small-list problems have their own minima
No4|Layers Pencil|2|mixed|Inside four or five, identity and sign tests, upper mass 29
Lift|No4|2|ordinary|d=2 or 3, no four and at least one triple for d=3
Cubic|Gram Pencil|3|mixed|Earliest derivative, all supports and three exceptional circuits
FourthSlot|Cubic Cap|4|ordinary|Individual rank, R at most 20, T4(P^3,-)
TwoFactor||4|ordinary|Connected tensor column rank and its power version, no matching hypotheses
Odd|FourthSlot TwoFactor|4|ordinary|Even and odd matched blocks, R at most 18
Binary|Pencil|5|mixed|Double cubic contractions and pencil bound
View|Lift Pencil Binary|11.1-11.3|ordinary|Projected center, fixed tests and cubic spanning before budgets
Budget|Gram Cap Odd Binary View|5|mixed|Numerical ranges and coverage at each cap, with the individual and saturation tests
Saving|Binary Cap|6 and 10 J1|ordinary|Fourth contraction rank at low q, before any budget sign is used
Positive|Budget Saving|6|ordinary|Planar positive excess including rank 18
Fiber|Array TwoFactor|7|ordinary|Conditional moment-to-mass inequalities on ordered pairs
Proj|Gram|8|mixed|Conditional T4 test at actual mass 29
Tiny|Fiber Layers Cap|9|ordinary|Conditional tiny endpoint, two-kernel projections and arrays
J1|Saving FourthSlot Budget|10|ordinary|Greedy cost separate from low-priority completion
J2|J1|10|ordinary|Repeated cubics, active stars and determinant limits
FourthRank|J2|10|ordinary|Two ranks k,k' and flattening
Equal|FourthRank|10|ordinary|Wedge on E, zero star and derivative of beta
Unequal|FourthRank|10|ordinary|6/7, unmarked and marked projective descent at rank fifteen
J3|Equal Unequal|10|ordinary|Base exchange, E times G
J4|J3|10|ordinary|Two star orders and Taylor coefficients on one array
Hmass|J4 Fiber|7,10|ordinary|T4 vanishes and F4 holds. Strict exit above n. Pass equality to E13 or E14.
EqualLoad|Fiber Cap|10|ordinary|Conditional on T4 at fourteen, no lift restriction
E14|Hmass EqualLoad|10|ordinary|Five-space load if F4 is sharp at fourteen
E13|Hmass|12|ordinary|Single fixed component split when F4 is sharp at thirteen
D4|View FourthSlot Budget|11.4-11.5|ordinary|Projected budgets and fourth vanishing
D5|D4 Tiny|11.6-11.7|ordinary|Uniform eleven and projected fifth alternatives
L4|Binary FourthSlot Budget|12|ordinary|Low planar grades, fourth vanishing by two fresh parameters
Density|L4|13|ordinary|Curve squares, incidence, density and fifth propagation when M vanishes
PlanarTiny|Density Tiny|9,13|ordinary|Planar small endpoint after propagation, including the fixed rank nine case
T|Density Fiber|14.1|ordinary|Fifth flattening for nonzero M, with derivative conclusions only in equality
Split|T|14.2|ordinary|Degree two plus one and five plus three memberships
Graph|Split|14.3|ordinary|Projective descent on a generic graph
Nonbinary|T|15.1|ordinary|Ternary and quaternary ranks and larger ranks
Normal|Nonbinary|15.2|ordinary|Full normal degree at ten or triangle
Nine|PlanarTiny Split Gram Layers|16|ordinary|Rank nine and all three actual masses
Assembly|Budget Positive Hmass E14 E13 D4 D5 L4 PlanarTiny Proj Graph Normal Nine|17|mixed|Conditional branches for all sizes through 29 over the entire numerical census
Integer|Assembly|18|mixed|Open set and simultaneous integer choice
Seed||19|mixed|Seven prescribed rows, independent F8 input
Thirty|Seed|19|ordinary|Eight arbitrary rows, ordinary sets
Boundary|Integer Thirty|19|mixed|Exact threshold conditional on all antecedents""".splitlines()
D={s.split('|')[0]:s.split('|')[1].split() for s in dag}
assert len(D)==len(dag)==46
def checkD(d):
 done=set()
 for t,c in d.items():
  assert set(c)<=done and len(c)==len(set(c)),(t,c)
  done.add(t)
def closure(items,graph):
 # Every list is in proof order. An empty endpoint is the absent alternative.
 q=set(items)
 assert q<=set(graph),q-set(graph)
 for i in reversed(graph):
  if i in q:q.update(graph[i])
 return [j for j in graph if j in q]
def check_edges(d):
 checkD(d)
 for v in ('Odd','Fiber'):
  assert 'TwoFactor' in d[v]
 assert 'TwoFactor' in closure(['Tiny'],d)
 for v in ('Odd','Fiber','View','Saving','Tiny'):
  assert 'Budget' not in closure([v],d)
 assert 'Odd' not in closure(['Fiber'],d)
 assert {'Odd','View'}<=set(d['Budget'])
 assert all('Budget' in d[t] for t in ('D4','J1','L4','Positive'))
 assert {'Density','Tiny'}<=set(d['PlanarTiny']) and 'Tiny' not in closure(['Density'],d)
 assert not set(closure(['Thirty'],d))&set(closure(['Integer'],d))
 assert set(closure(['Boundary'],d))==set(d)
check_edges(D)
# Local chains accept screened bounds as hypotheses. Only these direct screen
# edges are deleted. Structural facts also needed locally are retained.
conditioned={'D4','J1','L4','Positive'}
local={k:[t for t in v if t!='Budget' or k not in conditioned] for k,v in D.items()}
checkD(local)
screen=set(closure(['Budget'],D))
assert 'Layers' not in closure(['J4'],local) and 'Layers' in closure(['J4'],D)
assert 'View' in closure(['D4'],local)
assert 'Odd' not in closure(['D4'],local) and 'Odd' in closure(['D4'],D)
dep=[['node','premises','paper_section','evidence','meaning','premises_given_screen','used_to_establish_screen']]
for row in dag:
 parts=row.split('|')
 t=parts[0]
 dep.append(parts+[' '.join(local[t]),int(t in screen)])
emit('dependencies',dep)
H={int(x['line'])-1:x for x in load('H175')}
L={int(x['source_record']):x for x in load('L38')}
R1={int(x['source_line'])-1:x for x in load('rank1')}
assert len(H)==175 and len(L)==38 and set(H).isdisjoint(L) and set(H)|set(L)==set(range(1,214))
assert len(R1)==15 and set(R1)<set(H)|set(L)
assert len(reg)==4575 and len({(x['N'],key(x)) for x in reg})==4575
assert [x for x in reg if x['N']=='29' and x['residual29_record']]==load('residual')
assert [key(x) for x in load('residual')]==[key(x) for x in res]
def admits(N,k):
 d,r,s,u,p=k
 return all(x+y>=r+1-N//2 for x,y in combinations(p,2)) and (N-8)*(N*r-sum(max(r-2*x,0)**2 for x in p))>=(8*r-2*s)**2
def rankword(w):
 # Only the last rank may use two digits, by sorting and the pair bound.
 assert 8<=len(w)<=9 and w.isdigit() and w[7]!='0'
 return tuple(map(int,w[:7]))+(int(w[7:]),)
def sector(k):
 d,r,s,u,p=k
 isolated=(r==13 and p==(3,)+(4,)*7)
 return 'H' if d==2 and r>=13 and not isolated else 'L'
ct=Counter()
ans=[['record','csv_line','d','R','S','sigma','sorted_ranks','profile_group','sector','branch','R_overlap','also_27','also_28','F4_max','F5_max','primary','secondary','primary_closure','section','scope','secondary_closure','beta_final_counts_window','unequal_window','primary_with_screen','secondary_with_screen']]
# Identify the applicable modules for every admitted key, including those
# outside the 213. A space joins requirements, including different cases.
outcomes={'H-fourth+strict':'Hmass','equality13':'E13','equality14':'E14',
          'matched28':'Odd','matched29':'Odd','individual':'FourthSlot',
          'L-lift+projectors':'D4 Proj','L-low+projectors':'L4 Proj',
          'lift-ordinary':'D5','positive':'Positive','tiny':'PlanarTiny',
          'fixed9':'PlanarTiny','planes9':'Nine'}
def endpoint(rt,r):
 if rt in ('five-fixed','five-moving'):
  assert r in (10,11,12)
  if r==10:return 'Graph Normal' if rt=='five-moving' else 'Split Normal'
  return 'Split Nonbinary'
 if rt=='tiny' and r==6:return 'L4' # first-jet dimension contradiction
 return outcomes[rt]
def chain(ends,r,u):
 if not ends:return [],[]
 # Unequal can arise only at rank fifteen in this window.
 def eligible(t):return t!='Unequal' or r==15 and u in (-1,0)
 loc=[t for t in closure(ends.split(),local) if eligible(t)]
 assert 'Budget' not in loc
 full=[t for t in closure(['Budget',*ends.split()],D) if eligible(t)]
 assert set(full)==set(loc)|screen
 return loc,full
def common(main,alt):
 return set(main)&set(alt) if alt else set(main)
mandatory={}; inclusive={};all_used=set()
for x in reg:
 n=int(x['N']);k=key(x);test(n,k);test(29,k)
 d,r,s,u,p=k;assert k in U
 rt=route(n,k);ct[n,rt]+=1
 assert rt==x['route'] and int(x['residual29_record'] or 0)==ids.get(k,0)
 assert 3*(r+1-p[0])-p[1]==int(x['F4_rhs']) and 4*(r+1-p[0])-2*p[1]==int(x['F5_rhs'])
 if d==2 and r<=12 and u==-2:assert p[-3]<=3
 if d==2 and r>=13 and u<=0 and rt not in ['individual','matched29','matched28']:
  assert int(x['F4_rhs'])>=29
 primary=endpoint(rt,r)
 pre,fullpre=chain(primary,r,u)
 all_used.update(fullpre)
 if n!=29 or k not in ids:continue
 assert x['sector']==sector(k)
 i=ids[k]
 z=H.get(i) or L[i]
 assert int(z.get('line',z.get('csv_line')))==i+1
 assert (int(z['R']),int(z['sigma']),z['ranks'])==(r,u,''.join(map(str,p)))
 assert rankword(z['ranks'])==p and x['profile_group']==res[i-1]['argument']
 if i in R1:assert key(R1[i])==k
 if i in H:
  assert int(z['X_rank_window'])==int(r==15 and u in (-1,0))
  assert int(z['P5_after_counts'])==int(r in (15,16) and u==0 and p[0]>=4 and p[-1]>=8)
  assert d==2 and int(z['S'])==s and x['sector']=='H'
  assert z['route']=={'H-fourth+strict':'F','equality14':'E','matched29':'O'}[rt]
 else:
  assert int(z['d'])==d and z['branch']==rt and z['argument']==x['profile_group'] and x['sector']=='L'
 second={9:'L4 Proj',11:'L4 Proj',15:'L4 Proj',24:'L4 Proj',32:'L4 Proj',35:'J4 Proj',38:'J4 Proj',40:'J4 Proj',36:'D4 Fiber',39:'D4 Fiber',41:'D4 EqualLoad'}.get(i,'')

 if second:assert not admits(28,k)
 if u==-2:assert not admits(28,k)
 alt,fullalt=chain(second,r,u)
 mandatory[i]=common(pre,alt)
 inclusive[i]=common(fullpre,fullalt)
 assert inclusive[i]==mandatory[i]|screen
 ans.append([i,i+1,d,r,s,u,z['ranks'],x['profile_group'],x['sector'],rt,int(i in R1),
 int(admits(27,k) and r<=16),int(admits(28,k)),x['F4_rhs'],x['F5_rhs'],primary,second,' '.join(pre),' '.join(DR.split('|')[2] for DR in dag if DR.split('|')[0] in primary.split()),'ordinary and finite, local closures assume Budget',' '.join(alt),z.get('P5_after_counts','0'),z.get('X_rank_window','0'),' '.join(fullpre),' '.join(fullalt)])
assert [r[0] for r in ans[1:]]==list(range(1,214))
assert sum(x[10] for x in ans[1:])==15 and sum(bool(x[16]) for x in ans[1:])==11
assert [sum(x[j] for x in ans[1:]) for j in (11,12)]==[21,92]
assert [r[0] for r in ans[1:] if len(r[6])>8]==[201,203]
assert all_used==set(closure(['Assembly'],D))-{'Assembly'}
assert len(mandatory)==len(inclusive)==213
def affected(t,book):return [i for i in book if t in book[i]]
def check_impact(mandatory,inclusive):
 assert all(inclusive[i]==mandatory[i]|screen for i in mandatory)
 assert not affected('Budget',mandatory) and len(affected('Budget',inclusive))==213
 assert set(affected('TwoFactor',mandatory))==set(affected('Fiber',mandatory))|set(affected('Odd',mandatory))
 assert len(affected('Odd',mandatory))==39 and len(affected('Fiber',mandatory))==149
 assert affected('Unequal',mandatory)==list(range(92,134))
 assert len(affected('D4',mandatory))==10 and affected('E13',mandatory)==[37]
 assert not set(affected('Hmass',mandatory)) & {35,38,40}
check_impact(mandatory,inclusive)
emit('proof213',ans)
impact=[['node','lost_all_listed_local_exits','records_after_admission','affected_with_screen','records_with_screen','used_to_establish_screen','in_upper_assembly','in_integer_argument','in_thirty_argument']]
for t in D:
 ls=affected(t,mandatory)
 fs=affected(t,inclusive)
 impact.append([t,len(ls),' '.join(map(str,ls)),len(fs),' '.join(map(str,fs)),int(t in screen),
                *[int(t in closure([end],D)) for end in ('Assembly','Integer','Thirty')]])
emit('impact',impact)
print('PASS incidence keys',len(U),len(H),len(L),len(R1),'overlap, endpoints',Counter(x[15] for x in ans[1:]))
print('PASS complete dependency graph',len(D),'nodes',sum(map(len,D.values())),'edges')
print('PASS screened prerequisites',len(screen),'and local paths for 213 records, alternatives 11')
print('PASS local TwoFactor losses',len(affected('TwoFactor',mandatory)),'versus',len(affected('TwoFactor',inclusive)),'including screen')
print('PASS rank strings: only records 201,203 have a two-digit final rank')
for n in (27,28,29): print(n,{k:v for (m,k),v in ct.items() if m==n})
def reject(fun):
 try:fun()
 except AssertionError:return
 raise AssertionError('negative mutation accepted')
reject(lambda:checkD({**D,'Array':['Assembly']}))
def identity(k,i):assert k==key(res[i-1])
reject(lambda:identity(key(res[0]),2)) # same eight ranks, different lift
def partition(h,l):assert h|l==set(range(1,214)) and not h&l
reject(lambda:partition(set(H)-{35},set(L)|{38}))
print('REJECT a cycle, swapped lift, dropped H and duplicated row')
reject(lambda:check_edges({**D,'Odd':[*D['Odd'],'Budget']}))
reject(lambda:check_edges({**D,'View':[*D['View'],'Budget']}))
for t,a in [('D4','Budget'),('Fiber','TwoFactor'),('Odd','TwoFactor'),('PlanarTiny','Tiny')]:
 reject(lambda:check_edges({**D,t:[u for u in D[t] if u!=a]}))
reject(lambda:check_impact({**mandatory,37:mandatory[37]|{'Budget'}},inclusive))
reject(lambda:check_impact(mandatory,{**inclusive,37:inclusive[37]-{'Budget'}}))
print('REJECT Budget on Odd or View, missing D4 screen, missing TwoFactor edges, omitted Tiny, mixed scopes')

