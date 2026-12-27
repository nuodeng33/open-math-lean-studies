"""Standalone input/invariant tests. Optional negative checks on an actual packet.
No fixture can be accepted as a Lean proof by these tests.
"""
from runner import *
import copy
from itertools import combinations
def reject(action,why):
 try:action()
 except (ValueError,TypeError,KeyError,IndexError,UnicodeDecodeError,zlib.error):return 1
 raise AssertionError('unexpected success: '+why)
def compare_reduced(plan):
 count=0
 for d in range(len(TAG)+1):
  for keys in combinations(TAG,d):
   sub=subset(plan,keys)
   expected=list(LOW)+[INPUT,BRIDGE]
   for k in keys:
    expected.extend(x for x in sub['legacy'][k]['modules'] if x not in expected)
    expected.append(case_module(k))
   if len(keys)==len(TAG):expected.append(ENDPOINT)
   require(sub['modules']==expected,'transitive closure '+label(keys))
   require(select(label(keys))==keys,'normalized labels')
   require(sub['roots']==([ENDPOINT]if len(keys)==5 else [case_module(k)for k in keys]or [BRIDGE]),'goal modules')
   for child in [(),keys[:1],keys[-1:],keys]:
    require(subset(sub,child)==subset(plan,child),'unstable subgroup')
   count+=1
 return count
def inputs(repo):
 r,p=inventory(repo,'all')
 require(len(p['modules'])==384 and sum(x['bytes']for x in p['sources'].values())==340235434,'source inventory')
 require(sum(r.stats[k]['count']for k in TAG)==57 and sum(r.stats[k]['terms']for k in TAG)==1910,'word count')
 require(max(r.stats[k]['max_terms']for k in TAG)==165,'all term lengths')
 q=p['legacy']['028']
 require(q['source']=='Split'and len(q['modules'])==141 and len(q['cuts'])==43,'split recovery')
 require(compare_reduced(p)==32,'32 subsets')
 old=p['legacy']
 require(sum(x['old_declarations']for x in old.values())==141663,'old declaration totals')
 for n in p['modules']:
  buf=r.content(n)
  require(digest(buf)==p['sources'][n]['src'] and len(buf)==p['sources'][n]['bytes'],n+' readback')
 # The bridge-only worker has no legacy dependency. Its inventory must
 # be byte-identical to the corresponding projection of the full set.
 _,bridge=inventory(repo,'bridge')
 require(bridge==subset(p,()),'bridge import compatibility')
 sample=0
 for key in ('19','028,028','002,','none','002;003','028,177'):
  sample+=reject(lambda:select(key),'selector')
 for key in TAG:
  bad=copy.deepcopy(r.words)
  bad[key]['raw'].pop()
  sample+=reject(lambda:header(bad),key+' incomplete input')
  bad=copy.deepcopy(r.words)
  bad[key]['raw'][0]='0x1'
  sample+=reject(lambda:build(bad,{k:original(k,r.content(old_orig(k)).decode())for k in TAG}),key+' wrong first coefficient')
  sample+=reject(lambda:verify(encode_json(bad),r.original),key+' unsigned input')
 sample+=reject(lambda:decode('0x0',10,64),'zero word')
 sample+=reject(lambda:decode('0x1f',10,64),'zero residue')
 sample+=reject(lambda:decode('0x10000000000000001',10,64),'repeated scalar')
 sample+=reject(lambda:decode('0x10000000000000000000001',9,80),'repeated ordering')
 sample+=reject(lambda:decode_packet(b'abcd'),'truncated archive')
 sample+=reject(lambda:validate(dict(identity=dict(selection='all',version='wrong')),p,r.wide),'bad version')
 j,files,s,cuts=r.legacy['028']
 m=next(iter(cuts))
 for choice in ([],[0],cuts[m]+cuts[m][-1:],cuts[m][:-1],[cuts[m][-1]+1]):
  sample+=reject(lambda:list(s.expand(m,files[m],choice)),'incorrect 028 partition')
 require(digest(normalized(HERE/'Lean'/destination(INPUT)))=='21a942cee32c1fbd4bbe4274d0d5007e1060a0e6d722da8a42fd6e2adee0cde9','shared header')
 print('INPUT AND HISTORICAL CHECKS ONLY',stamp(p),'sources',len(p['modules']),'subsets',32,'negative tests',sample)
 for k in ['bridge','002,003','020,041','028','all']:
  a=subset(p,select(k))
  print(k,len(a['modules']),stamp(a),flush=True)
def packet(repo,path,sha,selection):
 r,p=inventory(repo,selection)
 raw=b''.join(path.read_bytes().split())
 require(digest(raw)==sha,'external SHA')
 data=decode_packet(raw)
 ok=validate(data,p,r.wide)
 require(ok['selection']==label(select(selection)),'wrong coverage')
 n=0
 def invalid(item):
  nonlocal n
  n+=reject(lambda:validate(item,p,r.wide),'tampered packet')
 for k in ['flags','drivers','packages','inventory','old','words','version']:
  invalid(dict(data,identity=dict(data['identity'],**{k:'changed'})))
 for k in ['modules','roots']:
  invalid(dict(data,**{k:data[k][:-1]}))
 for k in ['counts','proofs','after','before','events','budget']:invalid(dict(data,**{k:{}}))
 for kind in ['strict','audit','kernel']:
  key,item=next((k,v)for k,v in data['events'].items()if v['request']['kind']==kind)
  def changed(**patch):
   invalid(dict(data,events=dict(data['events'],**{key:dict(item,**patch)})))
  changed(status=1)
  changed(seconds=-1)
  changed(digest='0'*64)
  changed(transcript='warning: forbidden\n',digest=digest(b'warning: forbidden\n'))
  changed(request=dict(item['request'],modules=[]))
  changed(request=dict(item['request'],command=[]))
  changed(request=dict(item['request'],sources={}))
  if kind=='strict':changed(created={})
  invalid(dict(data,events={k:v for k,v in data['events'].items()if k!=key and
      not (v['request']['kind']==kind and set(item['request']['modules']).intersection(v['request']['modules']))}))
 print('VERIFIED ACTUAL RECEIPT AND REJECTED',n,'mutations',ok)
if __name__=='__main__':
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--repo',type=Path,default=HERE.parent.parent)
 ap.add_argument('--verify',type=Path);ap.add_argument('--case',default='all');ap.add_argument('--sha')
 opt=ap.parse_args()
 if opt.verify:packet(opt.repo,opt.verify,opt.sha,opt.case)
 else:inputs(opt.repo)
