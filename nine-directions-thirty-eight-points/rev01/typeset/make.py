from pathlib import Path
import re
import subprocess,sys
# Supply a new output .tex path outside the candidate tree. No input is overwritten.
here=Path(__file__).resolve().parent
p=here.parent/'proof'
L=['Main_EN','Enumeration_EN','Low_EN','R9_EN','Fifth_EN','Fourth5','Stress','Cubics_EN','Dense_EN','Conclusion_EN']
out=''
for j,n in enumerate(L):
 s=(p/(n+'.md')).read_text()
 if j and j not in (3,5):out+='\n\n\\clearpage\n\n'
 s=s.replace('ᵀ',r'\({}^\top\)').replace('↦',r'\(\mapsto\)')
 s=s.replace('⊗',r'\(\otimes\)').replace('₀',r'\({}_0\)').replace('₁',r'\({}_1\)').replace('₇',r'\({}_7\)')
 s=s.replace('    1 + h_i + g_i ≤ a_i.',r'\[1+h_i+g_i\le a_i.\]').replace('    3f ≤ sum of g_i over those seven.',r'\[3f\le\sum_{i\in I}g_i,\qquad |I|=7.\]')
 s=s.replace('    sum_{i outside J} c_{J union {i}} = 0\n    sum_{i outside J} z_i c_{J union {i}} = 0.',r'\[\sum_{i\notin J}c_{J\cup\{i\}}=0,\qquad \sum_{i\notin J}z_i c_{J\cup\{i\}}=0.\]')
 s=s.replace('2^(k−1)',r'\(2^{k-1}\)')
 if n in ('Dense_EN','R9_EN'):
  s=re.sub(r'\\\[.*?\\\]|\\\(.*?\\\)|[a-zA-Z]_(?:\{[^{}]*\}|[a-zA-Z0-9])',lambda m:m[0] if m[0].startswith('\\') else r'\('+m[0]+r'\)',s)
  s=s.replace('binom(h,2)',r'\(\binom{h}{2}\)').replace('λ(t) f(t)',r'\(\lambda(t)f(t)\)')
 s=re.sub(r'^# ',f'# {j+1}. ',s,flags=re.M)
 out+=s+'\n'

prefix='\n'.join((here/n).read_text(encoding='utf-8') for n in ['top.tex','header.tex','title.tex'])
body=subprocess.run(['pandoc','-f','markdown+tex_math_single_backslash-implicit_figures','-t','latex'],input=out,encoding='utf-8',stdout=subprocess.PIPE,check=True).stdout
with Path(sys.argv[1]).open('x',encoding='utf-8') as f:
 f.write(prefix+'\n'+body+'\n'+r'\end{document}'+'\n')
