"""Rebuild and replay the five large balanced systems in Linux groups."""
from receipt import *
import argparse,subprocess,shutil,math
from contextlib import contextmanager
def absolute(x):
 require(x is not None and x.is_absolute(),'use absolute paths')
 return x.resolve()
def write_marker(path,buf):
 path.parent.mkdir(parents=True,exist_ok=True)
 tmp=path.with_name(path.name+'.pending.'+str(os.getpid())+'.'+str(time.time_ns()))
 with tmp.open('xb')as f:
  f.write(buf);f.flush();os.fsync(f.fileno())
 tmp.replace(path)
def retained(path,buf):
 if path.exists():require(path.is_file()and path.read_bytes()==buf,'changed file '+str(path));return
 write_marker(path,buf)
def check_environment(repo,plan,packages,bin_dir,out):
 require(sys.platform=='linux','only the Linux worker starts native processes')
 env={k:v for k,v in os.environ.items()if not k.startswith(('LEAN_','LAKE_'))}
 env.update(LEAN_SYSROOT=str(bin_dir.parent),LEAN_NUM_THREADS='1')
 paths=[out]
 def stdout(cmd,path):
  p=subprocess.run(cmd,cwd=path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  require(p.returncode==0,str(cmd[0])+' failed')
  return p.stdout.decode().strip()
 for key,hash0 in plan['pins'].items():
  d=packages/key
  require(stdout(['git','rev-parse','HEAD'],d)==hash0 and not stdout(['git','status','--porcelain','-uno'],d),'dependency '+key)
  f=d/'.lake/build/lib/lean'
  if f.is_dir():paths.append(f)
 require(any((p/'Mathlib').is_dir()for p in paths[1:]), 'missing Mathlib build')
 require((bin_dir/'lean').is_file()and (bin_dir/'leanchecker').is_file(),'binary directory')
 env['LEAN_PATH']=os.pathsep.join(map(str,paths))
 version=stdout([bin_dir/'lean','--version'],out)
 return version,env
def host_job(argv,cwd,env,log):
 start=time.monotonic()
 with log.open('xb')as f:
  p=subprocess.run(argv,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT)
 elapsed=round(time.monotonic()-start,3)
 txt=log.read_bytes().decode('utf8',errors='replace')
 require(txt.encode('utf8')==log.read_bytes(),'non-UTF8 log')
 print('process',str(argv[-1]),'exit',p.returncode,'seconds',elapsed,flush=True)
 if p.returncode:
  write_marker(log.with_suffix('.failure.json'),encode_json(dict(status=p.returncode,elapsed=elapsed,digest=sha_file(log),command=[Path(argv[0]).name,*argv[1:]],log=log.name)))
  raise RuntimeError('failed process, retained '+str(log)+'\n'+txt[-2000:])
 return txt,elapsed
@contextmanager
def ownership(target,resume):
 require(sys.platform=='linux','native build must be on Linux')
 import fcntl
 if resume:require((target/'Identity.json').is_file(),'no initialized output to resume')
 else:target.mkdir(parents=True,exist_ok=False)
 with (target/'owner.lock').open('a+b')as lock:
  fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
  yield
class Worker:
 def __init__(self,r,p,out,bin_dir,packages):
  self.r,self.p,self.out,self.bin=r,p,out,bin_dir
  self.j=r.wide
  self.work=out/'Build';self.logs=out/'Logs';self.checkpoints=out/'Checkpoints';self.attempts=out/'Attempts'
  for f in (self.work,self.logs,self.checkpoints,self.attempts):f.mkdir(exist_ok=True)
  self.objects={};self.events={}
  ver,self.env=check_environment(r,p,packages,bin_dir,self.work)
  self.signature=signature(p,ver)
  retained(out/'Identity.json',encode_json(self.signature))
  retained(out/'Inventory.json',encode_json(p))
  for f in self.work.rglob('*.olean'):
   require('.'.join(f.relative_to(self.work).with_suffix('').parts)in p['sources'],'unknown object '+str(f))
 def paths(self,key):return (self.checkpoints/(key+'.json'),self.logs/(key+'.log'))
 def register(self,key,item):
  ms=item['request']['modules'];kind=item['request']['kind']
  require(event_key(kind,ms)==key,'wrong event name')
  verify_event(item,kind,ms,self.p,self.objects,self.j)
  if kind=='strict':
   n=ms[0];require(fileset(self.work,n)==item['created'],'compiled object has changed '+n)
   self.objects[n]=item['created']
  if kind=='audit':retained(self.work/(key+'.lean'),probe(self.j,ms))
  if key in self.events:
   compare=lambda x:{k:v for k,v in x.items()if k!='seconds'}
   require(compare(item)==compare(self.events[key]),'incompatible checks '+key)
   return
  checkpoint,transcript=self.paths(key)
  retained(transcript,item['transcript'].encode())
  retained(checkpoint,encode_json(item))
  self.events[key]=item
 def capture(self,kind,ms):
  key=event_key(kind,ms);checkpoint,log=self.paths(key)
  if key in self.events:return
  req=request(self.p,kind,ms,self.objects,self.j)
  if checkpoint.exists():
   item=json.loads(checkpoint.read_bytes())
   require(item['request']==req and log.read_bytes()==item['transcript'].encode(),key+' retained checkpoint')
   self.register(key,item)
   return
  if kind=='strict':
   n=ms[0];src=self.r.content(n)
   retained(self.work/destination(n),src)
  if kind=='audit':retained(self.work/(key+'.lean'),probe(self.j,ms))
  path=self.attempts/(key+'.'+str(time.time_ns())+'.log')
  raw=req['command'];args=[self.bin/raw[0],*raw[1:]]
  print('running',key,flush=True)
  body,seconds=host_job(args,self.work,self.env,path)
  self.j.clean(body,key)
  made=fileset(self.work,n)if kind=='strict'else None
  row=dict(request=req,status=0,seconds=seconds,transcript=body,digest=digest(body.encode()),created=made)
  self.register(key,row)
 def accept_group(self,folder,allow_rebuild=False):
  folder=absolute(folder)
  require(folder!=self.out,'self join')
  raw=(folder/'Receipt.b64').read_bytes()
  require((folder/'SHA256.txt').read_text().strip()==digest(raw),'group transfer digest')
  data,counts=on_disk(folder,raw,self.p,self.j)
  require(data['identity']['version']==self.signature['version'],'compiler version across groups')
  rejected=set()
  for n in data['modules']:
   prior=data['before'][n]
   earlier=self.checkpoints/(event_key('strict',[n])+'.json')
   if n not in self.objects and earlier.exists() and all(external(d)or d in self.objects for d in self.p['sources'][n]['imports']):
    self.capture('strict',[n])
   if allow_rebuild and (n in self.objects and prior!=self.objects[n]or any(d in rejected for d in self.p['sources'][n]['imports'])):
    rejected.add(n)
    print('byte mismatch or changed dependency, require fresh build',n,flush=True)
    continue
   path=self.work/destination(n)
   frombase=folder/'Build'/destination(n)
   if n in self.objects:
    require(prior==self.objects[n],n+' inconsistent shared artifacts')
    continue
   retained(path,self.r.content(n))
   for ext,h in prior['parts'].items():
    dest=path.with_suffix(ext)
    if dest.exists():
     require(sha_file(dest)==h,str(dest)+' changed')
    else:
     tmp=dest.with_name(dest.name+'.import.'+str(time.time_ns()))
     shutil.copyfile(frombase.with_suffix(ext),tmp)
     require(sha_file(tmp)==h,'artifact changed during import')
     tmp.replace(dest)
   key=event_key('strict',[n])
   item=data['events'][key]
   ck,lg=self.paths(key)
   if ck.exists():
    existing=json.loads(ck.read_bytes())
    require(existing['created']==prior and lg.read_bytes()==existing['transcript'].encode(),'overlapping strict source')
    item=existing
   self.register(key,item)
  for key,item in data['events'].items():
   if item['request']['kind']=='strict'or rejected.intersection(item['request']['modules']):continue
   ck,lg=self.paths(key)
   if ck.exists():
    existing=json.loads(ck.read_bytes())
    require(lg.read_bytes()==existing['transcript'].encode(),'old log changed')
    item=existing
   self.register(key,item)
  retained(self.out/'Imported'/(counts['selection']+'.json'),encode_json(dict(packet=digest(raw),summary=counts,not_imported=sorted(rejected))))
  print('verified and imported',counts['selection'],counts['modules'],flush=True)
 def installed(self,kind):
  return {m for item in self.events.values()if item['request']['kind']==kind for m in item['request']['modules']}
 def check_batches(self,kind,names,size):
  present=self.installed(kind)
  new=[n for n in names if n not in present]
  for j in range(0,len(new),size):
   self.capture(kind,new[j:j+size])
 def execute(self,batch,kernel):
  # Never split the source further. Batch boundaries control only
  # independent audits and checker runs with the original module names.
  plan=self.p
  stages=[]
  first=[m for m in plan['modules']if m in LOW or m in (INPUT,BRIDGE)]
  stages.append(first);marked=set(first)
  for k in plan['keys']:
   items=[m for m in [*plan['legacy'][k]['modules'],case_module(k)]if m not in marked]
   stages.append(items);marked.update(items)
  if ENDPOINT in plan['modules']:stages.append([ENDPOINT])
  require([m for stage in stages for m in stage]==plan['modules'],'stage order')
  for stage in stages:
   step=math.lcm(batch,kernel)
   if step>32:step=max(batch,kernel)
   for i in range(0,len(stage),step):
    scope=stage[i:i+step]
    for n in scope:self.capture('strict',[n])
    self.check_batches('audit',scope,batch)
    self.check_batches('kernel',scope,kernel)
    print('covered',scope[-1],len(self.installed('kernel')),len(plan['modules']),flush=True)
  self.finish()
 def finish(self):
  plan=self.p
  require(set(self.objects)==set(plan['modules']),'partial build')
  after={m:fileset(self.work,m)for m in plan['modules']}
  require(after==self.objects,'changed artifacts')
  require(self.signature==signature(plan,self.signature['version']),'changed scripts')
  counts={};claims={}
  for key,item in self.events.items():
   req=item['request'];ms=req['modules']
   table,goals0=verify_event(item,req['kind'],ms,plan,self.objects,self.j)
   counts.update(table);claims.update(goals0)
  packet=dict(identity=self.signature,modules=plan['modules'],roots=plan['roots'],before=self.objects,after=after,
           events=self.events,counts=counts,proofs=claims,budget=dict(axioms=sorted(ALLOWED),trust=0))
  raw=payload(packet)
  report,info=on_disk(self.out,raw,plan,self.j)
  require(report==packet and info['selection']==plan['selection'],'serialization')
  retained(self.out/'Receipt.b64',raw)
  retained(self.out/'SHA256.txt',(digest(raw)+'\n').encode('ascii'))
  retained(self.out/'Summary.json',encode_json(info))
  print('REPLAY VERIFIED',json.dumps(info,ensure_ascii=False),'SHA256',digest(raw),flush=True)
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--repo',type=Path,default=HERE.parent.parent)
 ap.add_argument('--case',default='all',help='all, bridge or comma-separated case numbers')
 ap.add_argument('--bin',type=Path)
 ap.add_argument('--packages',type=Path)
 ap.add_argument('--output',type=Path)
 ap.add_argument('--join',type=Path,action='append',default=[])
 ap.add_argument('--resume',action='store_true')
 ap.add_argument('--rebuild-conflicts',action='store_true')
 ap.add_argument('--batch',type=int,default=8)
 ap.add_argument('--kernel-batch',type=int,default=4)
 ap.add_argument('--verify',type=Path)
 ap.add_argument('--verify-output',type=Path)
 ap.add_argument('--sha')
 ap.add_argument('--read',type=Path)
 ap.add_argument('--part',type=int,default=0)
 opt=ap.parse_args()
 modes=[opt.output,opt.verify,opt.verify_output,opt.read]
 require(sum(x is not None for x in modes)<=1,'choose one action')
 require(not (opt.resume or opt.join)or opt.output is not None,'join and resume require output')
 require(1<=opt.batch<=16 and 1<=opt.kernel_batch<=16,'batch range')
 if opt.read:
  raw=(opt.read/'Receipt.b64').read_bytes();n=(len(raw)+11999)//12000
  require(0<=opt.part<=n,'piece index')
  if opt.part:print(raw[(opt.part-1)*12000:opt.part*12000].decode('ascii'))
  else:print('pieces',n,'characters',len(raw),'SHA256',digest(raw))
  return
 r,p=inventory(opt.repo,opt.case)
 requested=label(select(opt.case))
 if opt.verify or opt.verify_output:
  file=opt.verify if opt.verify else opt.verify_output/'Receipt.b64'
  raw=b''.join(file.read_bytes().split())
  require(digest(raw)==opt.sha,'external packet SHA256')
  if opt.verify:summary=validate(decode_packet(raw),p,r.wide)
  else:_,summary=on_disk(opt.verify_output,raw,p,r.wide)
  require(summary['selection']==requested,'requested system or group missing')
  print('VERIFIED',json.dumps(summary,ensure_ascii=False),flush=True)
 elif opt.output:
  out,packages,bin_dir=map(absolute,(opt.output,opt.packages,opt.bin))
  with ownership(out,opt.resume):
   w=Worker(r,p,out,bin_dir,packages)
   for group in opt.join:w.accept_group(group,opt.rebuild_conflicts)
   w.execute(opt.batch,opt.kernel_batch)
 else:
  print('SOURCE AND OLD EVIDENCE ONLY',requested,len(p['modules']),sum(x['bytes']for x in p['sources'].values()),stamp(p))
if __name__=='__main__':main()
