"""Create TeX in a new build directory. Run XeLaTeX twice."""
from pathlib import Path
import re,subprocess,sys
here=Path(__file__).resolve().parent
names='Start_EN Enumeration_EN Fourth_EN Stress39 Dense39 Lines_EN Nine_EN FifthSmall_EN Fifth12_EN SixLayers_EN Triple_EN Bridge_EN Boundary_EN Conclusion_EN S4_EN'.split()
alltext='\n\n'.join((here.parent/'proof'/(n+'.md')).read_text().strip() for n in names)
parts=re.split(r'^# ',alltext,flags=re.M)[1:]
assert len(parts)==15
chapters=[]
for j,s in enumerate(parts,1):
    pre='\n\n\\clearpage\n\n' if j in (2,8,10,15) else '\n\n'
    chapters.append(pre+'# '+str(j)+'. '+s.strip())
body=subprocess.run(['pandoc','-f','markdown+tex_math_single_backslash-implicit_figures','-t','latex'],input=''.join(chapters),encoding='utf-8',stdout=subprocess.PIPE,check=True).stdout
for value in ('0.68','0.16','0.16'):
    body=body.replace(r'\real{0.3333}',r'\real{'+value+'}',1)
for value in ('0.115','0.125','0.135','0.10','0.525'):
    body=body.replace(r'\real{0.2000}',r'\real{'+value+'}',1)
# Keep the PDF anchors with headings and a displayed equation with its argument that start a fresh page in this edition.
for head in [r'\subsection{Local controls}',r'\section{13. Closing the cover}',
             r'\subsection{An algebraic near miss}',r'\subsection{T3. Three coordinates',
             'In a slice label the positive pairs']:
    body=body.replace(head,'\\clearpage\n\n'+head,1)
prefix='\n'.join((here/n).read_text() for n in ['top.tex','header.tex'])
tex=prefix+'\n'+body+'\n'+r'\end{document}'+'\n'
with Path(sys.argv[1]).open('x',encoding='utf-8') as f:f.write(tex)
