"""Countermodels to the bare rank constraints. No realizability claimed."""
if not __debug__:
    raise RuntimeError("run with assertions enabled")
halves=[
 [1,1,13,9,81,44,310,139,813,309,1545,506,2189,1516],
 [1,1,20,14,195,106,1203,545,5263,2059,17368,5990,44868,13823,92941,25802,156838,39462,217831,49847,250506],
 [1,1,26,18,331,180,2704,1234,15886,6307,71487,25228,256162,81506,750189,217349,1828586,485839,3758760,920537,6577830,1490393,9866745,2073591,12744545,2488309,14215070]]
for half in halves:
    c=half+half[::-1]
    m=len(c)-1
    S=sum(c)
    N=2**((m+1)//2)+2
    assert c[0]==1 and c[1]>=1 and min(c)>=0 and c==c[::-1]
    assert S<=N and 2**(m+1)<N**2<=2**(m+2)
    def h(t):return sum(c[:t+1])
    def U(t):return sum(i*v for i,v in enumerate(c[:t+1]))
    assert all(U(t)+U(t+2)>=m*h(t)for t in range(m+1))
    R=max(j for j in range(2,m+1)if 2**(j-1)*(m-j+2)<=N)
    assert h(2)<m-R+2
    print(m,'S',S,'cap',N,'old constraints pass, h(2)',h(2),'below new minimum',m-R+2)
