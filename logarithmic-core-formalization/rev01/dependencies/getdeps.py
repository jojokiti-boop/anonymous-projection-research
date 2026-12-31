import json,subprocess,concurrent.futures,pathlib
def get(p):
 dest=pathlib.Path('.lake/packages')/p['name']
 dest.mkdir(exist_ok=True,parents=True)
 tar=p['name']+'.tgz'
 subprocess.run(['curl','--max-time','110','--retry','2','-fLsS',p['url'].replace('github.com','codeload.github.com')+'/tar.gz/'+p['rev'],'-o',tar],check=True)
 subprocess.run(['tar','xzf',tar,'--strip-components=1','-C',str(dest)],check=True)
 print(p['name'])
with concurrent.futures.ThreadPoolExecutor(6) as ex: list(ex.map(get,json.load(open('lake-manifest.json'))['packages']))
