"""Audit link annotations and include the project URL in every source fragment."""
from pathlib import Path
import sys
import fitz

root = Path(__file__).resolve().parents[2]
url = "https://github.com/PolloXDDD/pnp-trial-astra-repo"
paths = [f for base in root.iterdir() if base.is_dir() and base.name != '.git'
         for f in base.rglob('*.tex')]
for path in sorted(paths):
    source = path.read_text()
    if url not in source and '--tag-components' in sys.argv and r'\documentclass' not in source:
        path.write_text('% Research archive ' + url + '\n' + source)
    elif url not in source and '--tag-components' in sys.argv and path.name.startswith("preamble"):
        path.write_text('% Research archive ' + url + '\n' + source)
    assert url in path.read_text(), path
print('Linked TeX files:',len(paths))
published = sorted((root/'output').rglob('*.pdf'))
for p in published:
    assert p.with_suffix('.tex').is_file(), p
    with fitz.open(p) as pdf:
        assert url in {link.get('uri') for link in pdf[0].get_links()}, p.name
        print(p.relative_to(root), len(pdf), 'pages, first-page link verified')
    if p.parent.name == 'versions':
        for f in [p,p.with_suffix('.tex')]:
            assert (root/'work/tex'/f.name).read_bytes() == f.read_bytes(), f
print(len(published),'published PDF files. All checks passed.')
