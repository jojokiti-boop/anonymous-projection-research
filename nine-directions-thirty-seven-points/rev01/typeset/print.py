from rows import tab
from pathlib import Path
import sys,subprocess
P=Path(__file__).resolve().parents[1]/'paper'
z=[(P/'head.tex').read_text()]
for n in 'Main Through36 reduction pencils Cover Low Five Nine Transfer Lower Notes'.split():
    f=P/(n+'.md')
    s=f.read_text().strip()
    if n=='Cover':s=s.replace('ROUTE_ROWS',tab(P.parent))
    t=subprocess.run(['pandoc','-f','markdown+tex_math_single_backslash+tex_math_dollars-implicit_figures-smart','-t','latex','--wrap=none'],input=s,text=True,capture_output=True,check=True).stdout
    z.append(t.replace(r'\label{',r'\label{'+n+'-'))
(Path(sys.argv[1])/'D37.tex').write_text(z[0]+'\n\\clearpage\n'.join(z[1:])+'\n\\end{document}\n')
