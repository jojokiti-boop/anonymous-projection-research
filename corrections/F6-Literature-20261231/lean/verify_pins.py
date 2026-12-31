import json,sys,pathlib,subprocess
root=pathlib.Path(sys.argv[1]).resolve()
here=pathlib.Path(__file__).resolve().parent
def head(p):
    return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
assert head(root)=='f897ebcf72cd16f89ab4577d0c826cd14afaafc7','Wrong Mathlib pin'
lock=json.loads((here/'mathlib-lake-manifest.json').read_text())
actual=json.loads((root/'lake-manifest.json').read_text())
assert actual==lock,'Wrong dependency manifest'
for pkg in lock['packages']:
    p=root/lock['packagesDir']/pkg['name']
    assert head(p)==pkg['rev'],f'Wrong {pkg["name"]} revision'
print('Pinned Mathlib plus all eight transitive Git revisions verified.')
