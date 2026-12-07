"""Optional Poppler-backed bounds and text checks for the rendered release PDFs."""
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

def inspect(path, lang):
    required = {
        "en": ["Clipped reciprocal weights", "Stability near the minimum", "conjecture10", "sharper upper bound by sharing cells", "thriller1982", "Conjecture 21", "CC BY 4.0"],
        "zh": ["截断倒数权重", "近极值结构的稳定性", "conjecture10", "共享格点：更强的上界", "thriller1982", "猜想 21", "CC BY 4.0"],
    }[lang]
    txt=subprocess.check_output(["pdftotext", "-enc", "UTF-8", path, "-"]).decode()
    squash=lambda s:re.sub(r"\s+", "", s)
    assert all(squash(r) in squash(txt) for r in required), path
    assert "\ufffd" not in txt and "earpage" not in txt, path
    x=ET.fromstring(subprocess.check_output(["pdftotext", "-bbox-layout", path, "-"]))
    ns="{http://www.w3.org/1999/xhtml}"
    pages=list(x.iter(ns+"page"))
    words=0
    for k,p in enumerate(pages,1):
        w,h=(float(p.attrib[key]) for key in ("width","height"))
        for o in p.iter(ns+"word"):
            x0,x1,y0,y1=(float(o.attrib[key]) for key in ("xMin","xMax","yMin","yMax"))
            assert 12<=x0<=x1<=w-12 and 12<=y0<=y1<=h-12, (path,k,o.attrib)
            words+=1
    print(f"{lang}: {len(pages)} pages, {words} word boxes within margin; expected headings extract correctly")

if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("usage: python3 tests/pdf_layout.py ENGLISH.pdf CHINESE.pdf")
    inspect(sys.argv[1],"en")
    inspect(sys.argv[2],"zh")
