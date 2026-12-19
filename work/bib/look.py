import subprocess, json, sys, os, urllib.parse as url, pathlib
root=pathlib.Path(__file__).parent
def search(q,limit=12,mode='o',field=''):
    fil=root/(mode+'2_' + url.quote_plus(q+field)+str(limit)+'.json')
    if not fil.exists():
        if mode=='o':
            query = {'search':q,'per-page':limit,'select':'title,doi,publication_year,open_access,id'}
            if field:query['filter']=field
            addr='https://api.openalex.org/works?'+url.urlencode(query)
        if mode=='c':addr='https://api.crossref.org/works?'+url.urlencode({'query.title':q,'rows':limit,'select':'title,DOI,author,published,link'})
        if mode=='d':addr='https://dblp.org/search/publ/api?'+url.urlencode({'q':q,'h':limit,'format':'json'})
        subprocess.run(['curl','-sSL','--max-time','35',addr,'-o',str(fil)])
    try:
        data=json.loads(fil.read_text())
        if mode=='o':
            for r in data['results']:print(r['publication_year'],r['title'], (r['doi'] or ''), r['open_access'].get('oa_url') or '')
        elif mode=='c':
            for r in data['message']['items']:print(r.get('published',{}).get('date-parts', [['']])[0][0], ' '.join(r.get('title',[])),r.get('DOI',''), ' '.join(b.get('family','') for b in r.get('author',[])))
        elif mode=='d':
            for r in data['result']['hits']['hit']:print(r['info']['year'],r['info']['title'],r['info'].get('ee',''))
    except Exception as e: print(e,fil.read_text()[:500] if fil.exists() else 'no file')
if __name__=='__main__': search(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 12,sys.argv[3] if len(sys.argv)>3 else 'o',sys.argv[4] if len(sys.argv)>4 else '')
