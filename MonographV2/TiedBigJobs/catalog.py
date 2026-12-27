"""Recheck the original receipts and expose the exact modules they cover.
No new compilation is credited in this stage.
"""
from bridges import *
import importlib.util
from functools import lru_cache
from collections import Counter
from dataclasses import dataclass
import os,sys,time
sys.dont_write_bytecode=True

SOURCE={
 'Finite':('ce970b1a9313558e12368c77fee9b910d089c64472b5a052ab3ab3eadcd2c614','ebf53fd8258d123b240fe31da3a3844ff1e9ffd9fdbb3d8960aee0f0510b4b6c'),
 'Large':('9fdd5ef075cc3c4780422924d834da02e617a50e7ba96b71aa436623cbad2c73','e0b9664cf1cb6fe41a2081143baa72e8011489faf81bfec25fdb117fa513322c'),
 'Wide':('c997c4b88d88b4838153c3c2c973b11881cf1a7f73f55b1981f15a88cbd7cdf1','fa9bd8704c5908ad9b39ed478777a0f26d2e81881893a6efa24234016b00fad4')}
HISTORY={
 '002':('Finite','bdd8d1c8e60789a2d949531d2796bb793b1f9266d5809e87e4487464d6a685b8',49,15271),
 '003':('Large','2e36e31147835f8b162b831b2e0be40a7fa65d12a97205c8d622fd7f277452ab',147,48577),
 '020':('Wide','ef8bdf3c88ace9f07efb5a10a2266db6316f5d69f2cfd29426dd468d5acf4850',31,26265),
 '028':('Split','4f1a176d2dd4ba9a39beff6b45fdc58df8be8421a2e265b1b8b8656cbfeca932',141,36623),
 '041':('Wide','86965f06bfe88e80f1b4752e28abb8da4857ac06e478ae3becede93f7a2fa735',36,14927)}
LOW={
 'BReflection.TransferSoundness':('Finite','3be62d7a5711fd730e06bd26484cd73392321cbd5accc72f91965808cad4f8f7'),
 'BReflection.TransferChunk':('Finite','a160fe2384371d05f6da0038373811d0c8be991a60cfb073ec6aba9298305e93'),
 'BReflection.TransferChunkSoundness':('Finite','ebc5020c6cd40c7656c904933821d2bbfe1521424fb1444ee66a2f7f7f069d45'),
 'BReflection.TransferFamily':('Chapter03','5caab6b90e711b3912a9a93ad5e40a38a25ccac351eb2a025be62827a8b245fb'),
 'BReflection.TransferWideSoundness':('Chapter03','bb0dab12fbfcc9f1f81b5979f9254b53bcfb6db3a6b159d48fc39aa8bec6baee')}
SPLIT='117e2df7f28015e98d40ba4fe0bda0fef5c53b8e2328079bee7f953f5f550431'
LEAN='6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
FLAGS=['-j1','--trust=0','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-R','.','-DElab.async=false']
ALLOWED={'propext','Classical.choice','Quot.sound'}
IMPORT=re.compile(r'(?m)^(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)\s*$')
BAD=re.compile(r'(?m)^\s*(?:(?:public|private|meta|noncomputable)\s+)*(?:axiom|sorry|admit|unsafe)\b|\b(?:sorryAx|native_decide|ofReduceBool|ofReduceNat)\b')
def encode_json(x):
 return json.dumps(x,ensure_ascii=False,separators=(',',':'),sort_keys=True,allow_nan=False).encode('utf8')
def stamp(x):return digest(encode_json(x))
def normalized(f):return f.read_bytes().replace(b'\r\n',b'\n')
def external(s):return s=='Lean'or s.startswith('Mathlib.')
def select(s):
 if s=='all':return tuple(TAG)
 if s=='bridge':return ()
 keys=s.split(',')
 require(set(keys)<=TAG.keys() and len(keys)==len(set(keys))and keys,'unrecognized selection')
 return tuple(k for k in TAG if k in keys)
def label(keys):return 'all'if tuple(keys)==tuple(TAG)else ','.join(keys)if keys else 'bridge'
def load_module(f,h):
 require(digest(normalized(f))==h,str(f)+' driver')
 spec=importlib.util.spec_from_file_location('proof_'+h,f)
 m=importlib.util.module_from_spec(spec)
 spec.loader.exec_module(m)
 return m
def ids(chain):
 for m in chain:
  require(m and all(k.isidentifier()for k in m.split('.')),'invalid module name')
def _frame(src):
 text=src.decode('utf8')
 require(text.startswith('module\n')and not BAD.search(text),'prohibited override or placeholder')
 return dict(src=digest(src),bytes=len(src),imports=IMPORT.findall(text))
class Repository:
 def __init__(self,path):
  self.root=path.resolve()
  self.base=self.root/'MonographV2'
  self.original=(self.root/'Monograph/ABC/ReviewB/bases.json.xz').read_bytes()
  self.words,self.stats=verify(normalized(HERE/'tied_big_words.json'),self.original)
  lock=self.root/'StructureCompetition/Lean'
  self.pins={p['name']:p['rev']for p in json.loads((lock/'lake-manifest.json').read_bytes())['packages']}
  require(self.pins['mathlib']==MATHLIB and (lock/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.1','dependency lock')
  self.wide=self.driver('Wide')
  self.legacy={}
  self.files={}
  self.owners={}
  self.common={}
  for m,(root,sha)in LOW.items():
   buf=normalized(self.base/root/'Lean'/destination(m))
   require(digest(buf)==sha,m+' existing source')
   self.add(m,buf,None)
  old={}
  for k in TAG:
   family='Wide'if k=='028'else HISTORY[k][0]
   j=self.driver(family)
   spec=self.plan(family)
   m=old_orig(k);f=destination(m)
   item=spec['sources'][m]
   path=self.base/(family+'Jobs')/'Lean'/f
   buf=normalized(path)
   require(digest(buf)==item['source'],m+' original source')
   old[k]=original(k,buf.decode('utf8'))
  self.new=build(self.words,old)
  for m,buf in self.new.items():
   f=HERE/'Lean'/destination(m)
   require(normalized(f)==buf,m+' source differs from deterministic original bridge')
  self.add(INPUT,self.new[INPUT],None);self.add(BRIDGE,self.new[BRIDGE],None)
 @lru_cache(None)
 def driver(self,family):
  script,pin_hash=SOURCE[family]
  j=load_module(self.base/(family+'Jobs')/'jobs.py',script)
  require(j.PIN==pin_hash and j.LEAN==LEAN and list(j.FLAGS)==FLAGS[:-1] and j.MATHLIB==MATHLIB,'pinned job '+family)
  return j
 @lru_cache(None)
 def plan(self,family):
  buf=normalized(self.base/(family+'Jobs')/'Plan.json')
  require(digest(buf)==SOURCE[family][1],'plan bytes')
  obj=json.loads(buf)
  require(obj['pins']==self.pins and obj['archive']==ORIGINAL, 'package pins')
  return obj
 def add(self,m,buf,src):
  ids([m]);rec=_frame(buf)
  if m in self.files:require(self.files[m]==rec,'nonidentical shared input '+m);return
  require(all(n in self.files or external(n)for n in rec['imports']),m+' import order')
  self.files[m]=rec
  if src is None:self.common[m]=buf
  else:self.owners[m]=src
 @lru_cache(1)
 def split_parts(self,k,parent):
  j,files,split,cuts=self.legacy[k]
  return dict(split.expand(parent,files[parent],cuts[parent]))
 def content(self,m):
  if m in self.common:buf=self.common[m]
  else:
   k,parent=self.owners[m]
   j,files,split,cuts=self.legacy[k]
   buf=files[parent]if parent not in cuts else self.split_parts(k,parent)[m]
  require(digest(buf)==self.files[m]['src'],m+' exact bytes')
  return buf
 def case(self,k):
  family,receipt,expected_modules,count=HISTORY[k]
  repo=self.base/(family+'Receipts')
  index=json.loads((repo/'Index.json').read_bytes())['jobs'][k]
  require(index['receipt']==receipt and index['inputs']==self.stats[k]['row'],k+' inventory')
  split=None
  if k=='028':
   require(family=='Split','028 requires certified reversible partitions')
   split=load_module(self.base/'SplitJobs/replay.py',SPLIT)
   j,plan,case,files=split.load(self.root,k)
   raw=(repo/'Evidence/028.b64').read_bytes().strip()
  else:
   j=self.driver(family)
   plan,case,files=j.inputs(self.root,k)
   raw=(repo/'Evidence'/k/'Receipt.txt').read_bytes().strip()
  require(digest(raw)==receipt,'signed packet '+k)
  rec=j.unpack(raw)
  require(plan['pins']==self.pins and case['row_sha256']==self.stats[k]['row']and case['goals']=={'1':old_name(k)},k+' statement')
  require(case['variables']==self.stats[k]['variables']and case['prime']==31 and case['generators']==self.stats[k]['count'],k+' input shape')
  require(case['fuel']==2502 and case['word_bits']==(64 if narrowed(k)else 80),k+' input decoder')
  original_case=original(k,files[old_orig(k)].decode('utf8'))
  require([decode(w,TAG[k][0],case['word_bits'])for w in original_case]==[decode(w,TAG[k][0],64)for w in self.words[k]['raw']],k+' reencoded equations')
  if split:
   totals=split.verify(j,k,plan,case,files,rec)
   require(rec['goals']==[old_name(k)] and len(rec['cuts'])==43 and len(files)==58,k+' split goal or cuts')
   source_key,obj_key='src','obj';cuts=rec['cuts']
  else:
   totals=j.verify(rec,k,plan,case,files)
   require(rec['goal']==(old_name(k)if k=='002'else [old_name(k)]),k+' goal')
   source_key,obj_key='source','object';cuts={}
  require(totals[0]==count==index['declarations'] and totals[1]==index['theorems'],k+' audit totals')
  self.legacy[k]=(j,files,split,cuts)
  names=[];old_hashes={}
  for m,s in files.items():
   parts=split.expand(m,s,cuts[m])if m in cuts else [(m,s)]
   for label0,data in parts:
    o=rec['objects'][label0]
    require(o[source_key]==o[source_key+'_after']==digest(data),label0+' source')
    require(o[obj_key]==o[obj_key+'_after'] and re.fullmatch('[0-9a-f]{64}',o[obj_key]),label0+' object')
    old_hashes[label0]=o[obj_key]
    self.add(label0,data,(k,m));names.append(label0)
  require(len(names)==expected_modules==index['modules'] and names==rec['order'],k+' replay inventory')
  require(names[-1]==old_prefix(k)+'.Final',k+' original endpoint')
  self.add(case_module(k),self.new[case_module(k)],None)
  return dict(source=family,receipt=receipt,original_modules=len(files),modules=names,objects=old_hashes,
      old_declarations=count,old_theorems=totals[1],cuts=cuts,statement=old_name(k),row=self.stats[k])
 def prepare(self,keys):
  require(keys==select(label(keys))and not self.legacy,'one selection per catalog')
  legacy={}
  for k in keys:
   legacy[k]=self.case(k)
   print('source and existing receipt',k,len(legacy[k]['modules']),legacy[k]['old_declarations'],flush=True)
  if tuple(keys)==tuple(TAG):self.add(ENDPOINT,self.new[ENDPOINT],None)
  roots=[ENDPOINT]if tuple(keys)==tuple(TAG)else [case_module(k)for k in keys]or [BRIDGE]
  needed=set();pending=roots.copy()
  while pending:
   n=pending.pop()
   if n in needed:continue
   needed.add(n)
   pending.extend(x for x in self.files[n]['imports']if not external(x))
  require(needed==self.files.keys(),'exact reachable module set')
  return dict(version=1,selection=label(keys),archive=ORIGINAL,keys=list(keys),roots=roots,
    narrow_words=WORDS,flags=FLAGS,lean=LEAN,mathlib=MATHLIB,pins=self.pins,
    modules=list(self.files),sources=self.files,legacy=legacy,new={m:digest(self.new[m])for m in self.files if m in self.new})
def inventory(repo,choice):
 r=Repository(repo)
 desc=r.prepare(select(choice))
 return r,desc
if __name__=='__main__':
 r,p=inventory(Path(sys.argv[1]),sys.argv[2]if len(sys.argv)>2 else 'all')
 print('SOURCE ONLY',len(p['modules']),sum(x['bytes']for x in p['sources'].values()),stamp(p),flush=True)
