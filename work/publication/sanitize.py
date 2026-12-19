"""Clean filter for archived public research downloads only.

Redacts response cookies, client identifiers and transient form values.
Does not download anything. The tracker only records paths and counts.
"""
import re
import sys
from pathlib import Path
dirs=(Path('work/rh'),Path('work/bib'))

def sanitize(path,data):
    label=Path(path)
    counters={}
    def sub(name,pattern,replacement,flags=re.IGNORECASE):
        nonlocal data
        data,n=re.subn(pattern,replacement,data,flags=flags)
        if n:counters[name]=counters.get(name,0)+n
    if label.suffix=='.head':
        sub('HTTP metadata',rb'(?im)^((?:set-cookie|cookie|authorization|proxy-authorization|x-api-key|x-auth-token|x-openai[-\w]+|x-cloud-trace-context|x-vercel-id|cf-ray|report-to|nel|server-timing|x-request-id|x-client-ip|x-forwarded-for|x-real-ip|x-timer|x-served-by|via):)[^\r\n]*',rb'\1 [redacted]')
        sub('nonce',rb"(\bnonce-)[a-z0-9+/=_-]{6,}",rb"\1[redacted]")
    if label.suffix in ('.raw','.html','.urls','.txt'):
        sub('HTML attributes',rb'''(\b(?:nonce|data-nonce|data-token|data-csrf|data-auth-token|data-csrf-token)\s*=\s*["'])[^"'<>\s]{5,}''',rb'\1[redacted]')
        sub('form fields',rb'''(<input\b(?=[^>]{0,700}\b(?:name|id)=["'][^"']*(?:nonce|csrf|fkey|token)[^"']*["'])[^>]{0,700}\bvalue=["'])[^"']*''',rb'\1[redacted]')
        sub('embedded values',rb'''((?:\\?["']|\b)(?:_wpnonce|nonce|csrf[-_]?token|consenttoken|access[-_]?token|refresh[-_]?token|session[-_]?id|fkey|xsrf|token|visitor[-_]?id|auth[-_]?token)\\?["']?\s*[:=]\s*\\?["'])(?!\$)[a-z0-9+.%/_=-]{5,}''',rb'\1[redacted]')
        sub('URL parameters',rb'''([?&](?:token|fkey|_wpnonce|session|access_token|auth|x-amz-signature)=)[^&\s"'<>#]+''',rb'\1[redacted]')
    return data,counters

def report():
    records=[]
    for root in dirs:
        for f in sorted(root.glob('*')):
            if f.is_file() and f.suffix in ('.head','.raw','.txt','.urls','.html'):
                data=f.read_bytes()
                new,counts=sanitize(f,data)
                if new!=data:
                    records.append(str(f)+'\t'+' | '.join(name+' '+str(n) for name,n in counts.items()))
                    assert sanitize(f,new)[0]==new,f
    path=Path(__file__).with_name('redactions.tsv')
    path.write_text('path\tredacted_fields\n'+'\n'.join(records)+'\n')
    print(len(records),'files with redactions, retaining all paths')

if __name__=='__main__':
    if len(sys.argv)==1:report()
    else:sys.stdout.buffer.write(sanitize(sys.argv[1],sys.stdin.buffer.read())[0])
