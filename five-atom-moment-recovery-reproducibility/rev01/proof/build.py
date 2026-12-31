"""Dependency-aware, deterministic output. Work only in a temporary build root."""
from pathlib import Path
import os, re, subprocess, concurrent.futures as cf
order=Path('modules.txt').read_text().split()
assert len(order)==len(set(order))
def deps(n):
  return set(re.findall(r'^import (\w+)\s*$',Path(n+'.lean').read_text(),re.M))&set(order)
def run(n):
  p=subprocess.run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  if p.returncode:raise RuntimeError(n+' failed '+str(p.returncode)+'\n'+p.stdout)
  return 'Building '+n+'\n'+p.stdout
jobs=int(os.getenv('F25_JOBS','2'))
assert jobs>=1
todo=order.copy()
done={}
with cf.ThreadPoolExecutor(jobs) as pool:
  busy={}
  while todo or busy:
    for n in todo.copy():
      if len(busy)==jobs:break
      if deps(n)<=done.keys():
        busy[pool.submit(run,n)]=n
        todo.remove(n)
    assert busy, todo
    for f in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
      n=busy.pop(f)
      done[n]=f.result()
      if os.getenv('F25_PROGRESS'):
        with open(os.environ['F25_PROGRESS'],'a') as g:print(n,file=g)
for n in order:print(done[n],end='')
