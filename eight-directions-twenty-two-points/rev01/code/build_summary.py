"""Optional Japanese PDF rebuild. Run from a fresh working directory."""
from pathlib import Path
from fontTools import subset
from fontTools.ttLib import TTFont
from lxml import html
import fitz,tempfile
folder=Path(__file__).resolve().parent.parent/'summary'
files=list(folder.glob('*.html'))
txt=''.join(html.fromstring(x.read_text()).text_content() for x in files)+'1234567890 '
temp=tempfile.TemporaryDirectory()
arcpath=Path(temp.name)
output=Path.cwd()/'rebuilt'
output.mkdir(exist_ok=True)
for name,style,key in [('Sans','Regular','R'),('Sans','Bold','B'),('Serif','Bold','T')]:
 path=arcpath/(key+'.otf')
 if path.exists():continue
 f=TTFont('/usr/share/fonts/opentype/noto/Noto'+name+'CJK-'+style+'.ttc',fontNumber=0)
 sub=subset.Subsetter(options=subset.Options(retain_gids=True))
 sub.populate(text=txt)
 sub.subset(f)
 f.save(path)
arc=fitz.Archive(str(arcpath))
css="""
@font-face{font-family:jp;src:url(R.otf)}
@font-face{font-family:jp;font-weight:bold;src:url(B.otf)}
@font-face{font-family:title;src:url(T.otf)}
*{margin:0;padding:0}
body{font-family:jp;color:#1c3344;font-size:10pt;line-height:1.58}
a{color:#106d73;text-decoration:underline}
sub,sup{font-size:7pt}
b,strong{font-family:jp;font-weight:bold}
"""
def col(h):return tuple(int(h[i:i+2],16)/255 for i in (0,2,4))
teal='056f70'; navy='123c52'
def render(node):
 return (node.text or '')+''.join(html.tostring(x,encoding='unicode') for x in node)
def box(p,x,y,w,s,sty='',h=790):
 s=s.replace('₂','<sub>2</sub>').replace('ᵢ','<sub>i</sub>')
 free,scale=p.insert_htmlbox((x,y,x+w,y+h),'<div style="'+sty+'">'+s+'</div>',css=css,archive=arc,scale_low=1)
 if free<0: raise ValueError(s)
 return h-free
def measure(x,s,sty):
 story=fitz.Story(html='<div style="'+sty+'">'+s.replace('₂','<sub>2</sub>').replace('ᵢ','<sub>i</sub>')+'</div>',user_css=css,archive=arc)
 m,r=story.place(fitz.Rect(0,0,x,800))
 return r[3]-23
def fill(p,x,y,w,h,c):
 p.draw_rect((x,y,x+w,y+h),fill=col(c),color=None)
def map_digits(d):
 # Some Noto CJK contextual digit glyphs lack a ToUnicode mapping after shaping.
 # Restore ASCII 0..9 for those glyphs, with no change to visible content.
 seen=set()
 for p in d:
  for f,*_ in p.get_fonts():
   key,ref=d.xref_get_key(f,'ToUnicode')
   if key!='xref':continue
   x=int(ref.split()[0])
   if x in seen:continue
   seen.add(x)
   old=d.xref_stream(x)
   if b'<f6b1> <f6ba>' not in old:
    rule=b'1 beginbfrange\n<f6b1> <f6ba> <0030>\nendbfrange\n'
    d.update_stream(x,old.replace(b'endcmap',rule+b'endcmap'))

def build(src,size,ts,gap):
 d=fitz.open()
 matrix='Table' in src.stem
 for ix,section in enumerate(html.fromstring(src.read_text()).xpath('//section')):
  p=d.new_page(width=595.28,height=841.89);x=45;w=505
  for target,y in [('header',34),('footer',798)]:
   el=section.find(target)
   box(p,x,y,w,render(el[0]),'font-size:8.8pt;color:#056f70;font-weight:bold')
   box(p,x,y,w,render(el[1]),'font-size:8.6pt;color:#405567;text-align:right')
   fill(p,x,y+19 if target=='header' else y-6,w,1 if target=='header' else 0.45,'1c4557' if target=='header' else 'a2b5bc')
  y=68
  for el in section:
   t=el.tag; cl=el.get('class'); z=render(el)
   if t in ['header','footer']: continue
   if t=='h1':
    y+=box(p,x,y,w,z,'font-family:title;font-size:19pt;color:#11364b;line-height:1.32')+10
   if t=='h2':
    y+=5
    y+=box(p,x,y,w,z,'font-size:11.6pt;color:#006968;font-weight:bold;line-height:1.48')+3
   if t=='p' and cl=='lead':
    sty=f'font-size:{size}pt;line-height:1.57'
    h=measure(w-22,z,sty)+14
    fill(p,x,y,w,h,'edf5f4');fill(p,x,y,3,h,teal)
    box(p,x+11,y+6,w-22,z,sty)
    y+=h+gap
   if t=='p' and cl!='lead':
    sty=f'font-size:{size if cl!="small" else 9.25}pt;line-height:1.59'
    y+=box(p,x,y,w,z,sty)+gap
   if t=='div':
    y+=box(p,x,y,w,z,'font-size:11.6pt;color:#0e4c5a; text-align:center;line-height:1.7')+gap
   if t=='table':
    widths=[99,206,200] if matrix else ([88,109,106,88,114] if cl=='nums' else [143,362])
    y+=3
    for j,row in enumerate(el.xpath('.//tr')):
     sty=[f'font-size:{ts}pt;line-height:1.48;'+('font-weight:bold;color:white' if not j else 'font-weight:bold;color:#12485f' if not k and matrix else 'color:#1b3445')+(';text-align:right' if k and cl=='nums' else '') for k,c in enumerate(row)]
     pad= 8.3 if matrix else 8.4
     h=max(measure(cw-12,render(c),s) for c,s,cw in zip(row,sty,widths))+pad*2
     fill(p,x,y,w,h,navy if j==0 else 'f1f5f6' if j%2==0 else 'ffffff')
     xx=x
     for c,s,cw in zip(row,sty,widths):
      actual=box(p,xx+6,y+pad-1,cw-12,render(c),s)
      if actual>h-2:print('check',actual,h)
      xx+=cw
     y+=h
     fill(p,x,y,w,0.4,'bbcbd1')
    y+=gap
  print(src.stem,ix,round(y,2),'footer 792')
 d.set_metadata({'title':html.fromstring(src.read_text()).find('.//title').text})
 map_digits(d)
 d.save(output/src.with_suffix('.pdf').name,garbage=4,deflate=True)
 for i,pg in enumerate(d):
  pg.get_pixmap(matrix=fitz.Matrix(1.25,1.25)).save(output/f'{src.stem}{i}.png')
for x in files:
 build(x,*((11.6,10.95,11) if 'Table' in x.stem else (11.55,10.65,10)))
