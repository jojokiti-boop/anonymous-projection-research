"""Literal imported, unchanged D37 public generator evaluated at 39. Optional extra check."""
import hashlib,json,sys,tempfile,zipfile
from pathlib import Path
p=Path(__file__).resolve().parents[1]
def ok(b,m):
    if not b:raise ValueError(m)
def run():
    sys.dont_write_bytecode=True
    with tempfile.TemporaryDirectory() as folder:
        with zipfile.ZipFile(p/'reference/D38_Rev01_Release.zip') as z:
            path=Path(z.extract('D38_Rev01_Release/reference/D37_Rev01_Release.zip',folder))
        ok(hashlib.sha256(path.read_bytes()).hexdigest()=='072f02633a7b91f0b0f90df2313c4dd53cfd26e323e480b8eb731c7ca736dd1a','D37')
        with zipfile.ZipFile(path) as z:z.extractall(folder)
        sys.path.insert(0,str(Path(folder)/'D37_Rev01_Release/tests'))
        import generate
        h=hashlib.sha256(Path(generate.__file__).read_bytes()).hexdigest()
        ok(h=='c3e0dea1ff06562a811eadd7192ecb4a1c630ce0f0bb708cc49c8ac443084b26','file')
        print('D37 unaltered generate.py',h,flush=True)
        out=generate.raw(39)
        raw=json.dumps(out['rows'],separators=(',',':')).encode()
        print(len(out['stages']),'stages',len(out['rows']),'rows',generate.faces.cache_info())
        print('row SHA256',hashlib.sha256(raw).hexdigest())
        ok(raw==(p/'data/rows39.json').read_bytes(),'byte match')
        print('PASS public raw(39) with original faces function')
if __name__=='__main__':run()
