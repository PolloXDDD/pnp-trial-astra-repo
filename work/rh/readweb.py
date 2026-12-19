from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,json,sys,html.parser,re,html
class Parser(html.parser.HTMLParser):
 def __init__(self):
  super().__init__();self.n=0;self.lines=[];self.hrefs=[]
 def handle_starttag(self,t,a):
  if t in ('style','svg','script','noscript'):self.n+=1
  elif t=='a' and 'href' in dict(a):self.hrefs.append(dict(a)['href'])
 def handle_endtag(self,t):
  if t in ('style','svg','script','noscript'):self.n=max(self.n-1,0)
 def handle_data(self,t):
  if not self.n and t.strip(): self.lines.append(' '.join(t.split()))
def grab(x):
 name,u=x
 result=subprocess.run(['curl','-sSL','--retry','1','--max-time','40','-D',name+'.head','-w','%{http_code} %{url_effective}',u,'-o',name+'.raw'],text=True,capture_output=True)
 if Path(name+'.raw').exists():
  s=Path(name+'.raw').read_text(errors='replace')
  q=Parser();q.feed(s);t='\n'.join(q.lines);Path(name+'.txt').write_text(t);Path(name+'.urls').write_text('\n'.join(q.hrefs))
  print(name,result.stdout,len(s),t[:140].replace('\n',' '),flush=True)
 else:print(name,result.stderr[:160])
def run(u):
 with ThreadPoolExecutor(6) as T:list(T.map(grab,u.items()))
if __name__=='__main__':run(dict((a.split('=',1)) for a in sys.argv[1:]))
