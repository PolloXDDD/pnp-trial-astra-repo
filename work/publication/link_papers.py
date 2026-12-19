"""Link existing project papers to their public repository without repaginating.

The first Git revision contains all unmodified files. Verify the entire
body of each linked paper against that revision before installing it.
"""
from pathlib import Path
import fitz
import subprocess
import shutil

root = Path(__file__).resolve().parents[2]
source = root/'work'/'tex'
original = 'f59e6a69c54fe8e174e857559688b7acba0eff6e'
address='https://github.com/PolloXDDD/pnp-trial-astra-repo'
footer=r'''\fancypagestyle{repository}{%
  \fancyhf{}%
  \fancyfoot[L]{\footnotesize Research archive\quad
  \url{https://github.com/PolloXDDD/pnp-trial-astra-repo}}%
  \fancyfoot[R]{\small\thepage}%
  \renewcommand{\headrulewidth}{0pt}}
\thispagestyle{repository}'''

def link(text):
    if r'\maketitle' not in text or r'\thispagestyle{repository}' in text: return text
    return text.replace(r'\maketitle',r'\maketitle'+'\n'+footer,1)

def first_build(path):
    return subprocess.check_output(['git','show',original+':'+str(path.relative_to(root))],cwd=root)

def main():
    for comp in [*source.glob('start*.tex'),source/'front8.tex']:
        text=comp.read_text()
        if link(text)!=text:
            comp.write_text(link(text))
    archive=root/'output'/'versions'
    for f in sorted(archive.glob('*.tex'),key=lambda p:int(p.stem.split('-v')[-1])):
        if int(f.stem.split('-v')[-1])>12:continue
        old=first_build(f)
        text=link(old.decode())
        assert f.read_bytes() in [old,text.encode()]
        path=source/f.name
        assert path.read_bytes() in [old,text.encode()]
        path.write_text(text)
        job=root/'work'/'review'/f.stem
        for i in range(1,4):
            with (job/('linked-pass%d.log'%i)).open('wb') as out:
                subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','-file-line-error',path.name],cwd=source,stdout=out,check=True)
        pdf=path.with_suffix('.pdf')
        a=fitz.open(stream=first_build(f.with_suffix('.pdf')),filetype='pdf')
        b=fitz.open(pdf)
        assert len(a)==len(b)
        assert address in [x.get('uri') for x in b[0].get_links()]
        for i in range(len(a)):
            rect=a[i].rect
            rect.y1-=54 if i==0 else 0
            for mode in ['words']:
                x,y=(doc[i].get_text(mode,clip=rect) for doc in (a,b))
                assert [j[4] for j in x]==[j[4] for j in y],(f.name,i)
            pix=b[i].get_pixmap(matrix=fitz.Matrix(.95,.95),colorspace=fitz.csGRAY)
            if i==0:pix.save(job/'linked-page-01.png')
        shutil.copyfile(path,f)
        shutil.copyfile(pdf,f.with_suffix('.pdf'))
        with (job/'linked-pages.txt').open('wb') as out:
            subprocess.run(['pdftotext','-layout',pdf.name,'-'],cwd=source,stdout=out,check=True)
        print(f.name,len(a),'pages, link verified and text unchanged outside footer',flush=True)
if __name__=='__main__':
    main()
