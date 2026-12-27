"""Independent checks on strict builds, declaration audits and kernel logs."""
from catalog import *
import base64,zlib
PARTS=('.olean','.olean.server','.olean.private','.ir','.ir.sig')
REQUIRED=set(PARTS[:3])
TARGETS={**{old_prefix(k)+'.Final':[old_name(k)]for k in TAG},
         **{case_module(k):[name(k)]for k in TAG},ENDPOINT:[NAMESPACE+'.allUnits'],
         BRIDGE:[NAMESPACE+'.from'+k for k in TAG]}
BUNDLE=('words.py','bridges.py','catalog.py','receipt.py','runner.py')
def driver_hashes():return {x:digest(normalized(HERE/x))for x in BUNDLE}
def sha_file(p):
 from hashlib import sha256
 h=sha256()
 with p.open('rb')as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def payload(data):return base64.b64encode(zlib.compress(encode_json(data),8))
def decode_packet(buf):
 require(0<len(buf)<=32_000_000,'size')
 x=zlib.decompressobj()
 raw=x.decompress(base64.b64decode(buf,validate=True),96_000_000)
 require(x.eof and not x.unused_data and not x.unconsumed_tail, 'complete receipt')
 data=json.loads(raw)
 require(encode_json(data)==raw,'canonical packet')
 return data
def descendants(selection,r):
 roots=[ENDPOINT]if tuple(selection)==tuple(TAG)else [case_module(k)for k in selection]or [BRIDGE]
 pending=roots.copy();seen=set()
 while pending:
  name0=pending.pop()
  if name0 in seen:continue
  seen.add(name0)
  pending.extend(n for n in r['sources'][name0]['imports']if not external(n))
 return roots,[n for n in r['modules']if n in seen]
def subset(inventory,selection):
 require(set(selection)<=set(inventory['keys']),'external system')
 roots,ms=descendants(selection,inventory)
 return dict(inventory,selection=label(selection),keys=list(selection),roots=roots,
    modules=ms,sources={n:inventory['sources'][n]for n in ms},
    legacy={k:inventory['legacy'][k]for k in selection},
    new={n:inventory['new'][n]for n in ms if n in inventory['new']})
def fileset(base,n):
 s=base/destination(n);require(s.is_file()and not s.is_symlink(),n+' source missing')
 ans={}
 for suffix in PARTS:
  p=s.with_suffix(suffix)
  if p.is_file():
   require(not p.is_symlink()and p.stat().st_size>0,n+' unsafe artifact')
   ans[suffix]=sha_file(p)
 require(REQUIRED<=ans.keys(),n+' missing object components')
 return dict(source=sha_file(s),parts=ans)
def parts_ok(entry):
 return set(entry)=={'source','parts'} and REQUIRED<=entry['parts'].keys()<=set(PARTS) and all(
    re.fullmatch(r'[a-f0-9]{64}',h) for h in [entry['source'],*entry['parts'].values()])
def signature(plan,version):
 require('4.37.1' in version and LEAN in version, 'compiler commit')
 return dict(version=version,drivers=driver_hashes(),inventory=stamp(plan),flags=FLAGS,packages=plan['pins'],
     selection=plan['selection'],old={k:x['receipt']for k,x in plan['legacy'].items()},words=WORDS)
def event_key(kind,ms):
 require(kind in ('strict','audit','kernel')and ms and len(ms)==len(set(ms)),'request')
 return (ms[0]+'.strict')if kind=='strict'else kind+'-'+stamp(ms)[:24]
def goals(ms):return [x for n in ms for x in TARGETS.get(n,[])]
def calls(kind,ms):
 if kind=='strict':
  require(len(ms)==1,'strict scope')
  src=destination(ms[0]);return ['lean',*FLAGS,'-o',src.with_suffix('.olean').as_posix(),src.as_posix()]
 if kind=='audit':return ['lean',*FLAGS,event_key(kind,ms)+'.lean']
 if kind=='kernel':return ['leanchecker','-v',*ms]
 raise ValueError('unknown process')
def probe(j,ms):return j.inspection(ms,goals(ms))
def request(plan,kind,ms,objects,j):
 require(all(m in plan['sources']for m in ms),'foreign module')
 require(len(ms)<=16 and len(ms)==len(set(ms))and ms,'module range')
 if kind=='strict':
  n=ms[0]
  inputs=[m for m in plan['sources'][n]['imports']if not external(m)]
 else:inputs=ms
 return dict(kind=kind,modules=ms,command=calls(kind,ms),sources={m:plan['sources'][m]['src']for m in ms},
   objects={m:stamp(objects[m])for m in inputs},audit=digest(probe(j,ms))if kind=='audit'else None)
def verify_event(row,kind,ms,plan,objects,j):
 key=event_key(kind,ms)
 require(set(row)=={'request','status','seconds','transcript','digest','created'},key+' fields')
 require(row['request']==request(plan,kind,ms,objects,j),key+' request')
 require(type(row['status'])is int and row['status']==0,key+' exit')
 require(type(row['seconds'])in (int,float)and 0<=row['seconds']<10**7,key+' timing')
 body=row['transcript']
 require(type(body)is str and digest(body.encode('utf8'))==row['digest'],key+' log')
 j.clean(body,key)
 if kind=='strict':
  n=ms[0];require(parts_ok(row['created'])and row['created']['source']==plan['sources'][n]['src'],n+' exact artifacts')
  if n in objects:require(row['created']==objects[n],n+' object after strict build')
 else:require(row['created']is None,key+' extra output')
 if kind=='kernel':j.check_kernel(body,ms)
 if kind=='audit':
  chunks=body.splitlines()
  main=[s for s in chunks if s.startswith('AUDIT ')]
  require(len(main)==len(ms) and chunks[:len(ms)]==main,key+' audit scope')
  table={}
  for s in main:
   m=re.fullmatch(r'AUDIT (\S+) (\d+) (\d+) ([A-P]*)',s)
   require(m is not None,key+' invalid audit line')
   label0,n,t,d=m.groups()
   require(label0 in ms and label0 not in table and len(d)==int(n),'declaration coverage')
   require(sum(x>='I'for x in d)==int(t),'theorem flags')
   table[label0]=[int(n),int(t)]
  rest='\n'.join(chunks[len(ms):]).strip()
  expected=goals(ms)
  if expected:deps=j.axioms(rest,expected)
  else:
   require(not rest,'trailing audit output');deps={}
  return table,deps
 return {},{}
def validate(record,inventory,j):
 keys=select(record['identity']['selection'])
 plan=subset(inventory,keys)
 sig=signature(plan,record['identity']['version'])
 require(sig==record['identity'],'compiler, pinned drivers, or sources')
 order=plan['modules']
 require(record['modules']==order and record['roots']==plan['roots'],'exact closure')
 objects=record['before']
 require(objects==record['after']and set(objects)==set(order),'artifact set changed')
 require(all(parts_ok(objects[n]) and objects[n]['source']==plan['sources'][n]['src']for n in order),'object shape')
 checked={k:{}for k in ('strict','audit','kernel')};totals={};claims={}
 events=record['events']
 for key,ev in events.items():
  kind=ev['request']['kind'];ms=ev['request']['modules']
  require(key==event_key(kind,ms),key+' key')
  table,deps=verify_event(ev,kind,ms,plan,objects,j)
  for m in ms:
   if kind=='strict':require(m not in checked[kind],m+' duplicate strict')
   checked[kind].setdefault(m,[]).append(key)
  for n,item in table.items():
   require(n not in totals or totals[n]==item,n+' different counts')
   totals[n]=item
  for goal,d in deps.items():
   require(goal not in claims or claims[goal]==d,'axiom disagreement '+goal)
   claims[goal]=d
 for k,v in checked.items():require(set(v)==set(order),k+' incomplete')
 require(set(totals)==set(order)and set(claims)==set(goals(order)),'terminal coverage')
 for n in order:
  if n in TARGETS and n!=BRIDGE:
   strict=events[event_key('strict',[n])]['transcript']
   wanted=TARGETS[n]
   require(j.axioms(strict,wanted)=={q:claims[q]for q in wanted},n+' final proof printout')
 require(all(set(v)<=ALLOWED for v in claims.values()),'unexpected dependencies')
 require(record['budget']=={'axioms':sorted(ALLOWED),'trust':0},'audit policy')
 require(record['counts']==totals and record['proofs']==claims,'summary mismatch')
 require(set(record)=={'identity','modules','roots','before','after','events','counts','proofs','budget'},'unknown top-level fields')
 return dict(selection=label(keys),modules=len(order),declarations=sum(x[0]for x in totals.values()),
   theorems=sum(x[1]for x in totals.values()),claims=goals(order),roots=plan['roots'])
def on_disk(output,raw,plan,j):
 packet=decode_packet(raw)
 summary=validate(packet,plan,j)
 base=output/'Build'
 for n in packet['modules']:require(fileset(base,n)==packet['after'][n],n+' local artifacts')
 for key,row in packet['events'].items():
  require((output/'Logs'/(key+'.log')).read_bytes()==row['transcript'].encode('utf8'),key+' text')
  q=row['request']
  if q['kind']=='audit':
   require((base/(key+'.lean')).read_bytes()==probe(j,q['modules']),key+' declaration probe')
 return packet,summary
