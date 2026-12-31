"""Bind seven components, retaining index links and bibliographic URLs."""
from pathlib import Path
import sys
import fitz

parts = [
  ("plane", "II. Signed projections and lifted directions", 16),
  ("edge", "III. Six-copy patterns", 8),
  ("stress", "IV. Skew forms and prescribed directions", 14),
  ("next", "V. Varying the lifted projection", 14),
  ("plane07", "VI. Reduction at mass 36", 16),
  ("Supplement", "VII. The endpoint at thirty-six", 14),
]
def bind(main, folder, out):
    if out.exists():
        raise FileExistsError(out)
    doc = fitz.open()
    toc = []
    for name,title,n in [("", "I. Nine fixed directions for planar multisets",30), *parts]:
        with fitz.open(folder/(name+".pdf") if name else main) as src:
            if len(src) != n:
                raise ValueError((name,n,len(src)))
            offset=len(doc)
            doc.insert_pdf(src,links=False)
            if name:
                toc.append([1,title,offset+1])
            else:
                toc.extend(src.get_toc())
            for i,page in enumerate(src):
                for l in page.get_links():
                    x={"from":l["from"]}
                    if l["kind"] == fitz.LINK_URI:
                        x.update(kind=fitz.LINK_URI,uri=l["uri"])
                    elif 0 <= l.get("page",-1) < len(src):
                        x.update(kind=fitz.LINK_GOTO,page=offset+l["page"],to=fitz.Point(0,0))
                    else:
                        raise ValueError(l)
                    doc[offset+i].insert_link(x)
    doc.set_toc(toc)
    doc.set_metadata({"title":"Nine fixed directions for planar multisets",
                      "author":"Kotaro Tanzawa",
                      "subject":"D37 Rev01 | Independent Researcher, Japan | Unrefereed preprint | 1 January 2027 | Original text CC BY 4.0",
                      "creator":"pdfLaTeX and PyMuPDF"})
    doc.save(out,garbage=3,deflate=True,no_new_id=True)
    doc.close()
    print(out, "112 pages",len(toc),"bookmarks")
if __name__=="__main__":
    bind(*map(Path,sys.argv[1:]))
