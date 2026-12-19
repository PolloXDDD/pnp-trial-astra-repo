"""Check all project paths and public blobs against the Git index.
Use --write to regenerate MANIFEST.tsv after staging intended changes.
The manifest excludes itself. Git LFS files must be checked out.
"""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from hashlib import sha1,sha256
import os, subprocess
from sanitize import sanitize

manifest = 'MANIFEST.tsv'
root=Path(__file__).resolve().parents[2]
os.chdir(root)
def git(*args):
    return subprocess.check_output(['git',*args])

staged={}
for entry in git('ls-files','--stage','-z').decode().split('\0'):
    if not entry: continue
    header,name=entry.split('\t',1)
    mode,oid,stage=header.split(' ')
    assert stage=='0' and mode in {'100644','100755','120000'},name
    if name!=manifest:staged[name]=mode,oid
ondisk=set()
for parent,dirs,files in os.walk('.',followlinks=False):
    if parent=='.': dirs.remove('.git')
    for name in dirs[:]:
        f=Path(parent)/name
        if f.is_symlink():
            files.append(name)
            dirs.remove(name)
    assert dirs or files,('Empty directory requires a marker',parent)
    for name in files:
        f=Path(parent)/name
        assert f.is_file() or f.is_symlink(),f
        if str(f)!=manifest:ondisk.add(str(f))
assert ondisk==staged.keys(), ('Path difference',sorted(ondisk^staged.keys())[:12])
lfs=set(git('lfs','ls-files','--name-only').decode().splitlines())
redacted={line.split('\t')[0] for line in Path('work/publication/redactions.tsv').read_text().splitlines()[1:]}
assert redacted<=ondisk and lfs<=ondisk
def blob(length):
    return sha1(('blob '+str(length)+'\0').encode())
def checksum(data):
    h=blob(len(data)); h.update(data)
    return h.hexdigest()
total=links=0
lines=['path\tmode\tpublic_bytes\tsha256\tgit_blob\tstorage']
for name in sorted(ondisk):
    f=Path(name)
    mode,oid=staged[name]
    assert f.is_symlink()==(mode=='120000'),name
    if mode=='120000':
        data=os.readlink(f).encode()
        label='symlink'
        size,digest,actual=len(data),sha256(data).hexdigest(),checksum(data)
        links+=1
    elif f.parent in (Path('work/rh'),Path('work/bib')) and f.suffix in {'.head','.raw','.urls','.txt','.html'}:
        src=f.read_bytes()
        data=sanitize(f,src)[0]
        assert data==src or name in redacted,name
        label='filtered' if name in redacted else 'blob'
        size,digest,actual=len(data),sha256(data).hexdigest(),checksum(data)
    else:
        label='blob'
        size=f.stat().st_size
        git_hash=blob(size); raw=sha256()
        with f.open('rb') as fh:
            for data in iter(lambda:fh.read(1024*1024),b''):
                raw.update(data);git_hash.update(data)
        digest,actual=raw.hexdigest(),git_hash.hexdigest()
        if name in lfs:
            label='git-lfs'
            pointer=('version https://git-lfs.github.com/spec/v1\noid sha256:'+digest+'\nsize '+str(size)+'\n').encode()
            actual=checksum(pointer)
    assert actual==oid,('Unstaged change or missing LFS data',name)
    total+=size
    lines.append('\t'.join([name,mode,str(size),digest,oid,label]))
text='\n'.join(lines)+'\n'
if '--write' in sys.argv:
    Path(manifest).write_text(text)
else:
    assert Path(manifest).read_text()==text,'Manifest differs from local files.'
print(f'{len(staged)} indexed paths excluding MANIFEST.tsv, {total:,} public bytes')
print(f'{len(lfs)} Git LFS files, {links} symbolic links, {len(redacted)} filtered site responses')
for ext in ['.tex','.pdf','.lean']:
    print(ext, sum(name.endswith(ext) for name in staged))
print('No missing or extra project paths. All blob identities match.')
