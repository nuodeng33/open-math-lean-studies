import SevenCoefficientSemantics
import SevenOriginalGraphData
namespace ChapterSixVolume
open scoped BigOperators
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def sevenAddG {α:Type*} [Add α] [Mul α] [OfNat α 0] [Inhabited α]
    (n:Nat) (l:List (Array α×α)):Array α:=
  Array.ofFn (fun i:Fin n=>l.foldl (fun s p=>s+p.2*p.1[i.val]!) 0)

theorem sevenAddG_meaning {g:Array GraphOp} (n:Nat) (l:List (Array (Matched g)×Matched g))
    (k:Fin n) (x:Nat→ℝ):
    ((sevenAddG n l)[k.val]!).meaning x=
      (l.map fun p=>p.2.meaning x*p.1[k.val]!.meaning x).sum:=by
  rw [sevenAddG,Array.getElem!_eq_getD,array_getD_ofFn_fin,matched_foldl_meaning]
  simp

@[simp] theorem project_sevenAddG {g:Array GraphOp} (n:Nat) (l:List (Array (Matched g)×Matched g)):
    (sevenAddG n l).map Matched.project=
      sevenAddG n (l.map fun p=>(p.1.map Matched.project,p.2.project)):=by
  unfold sevenAddG
  rw [Array.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  have h:∀ s:Matched g,
      ((l.foldl (fun s p=>s+p.2*p.1[i.val]!) s)).project=
      (l.map fun p=>(p.1.map Matched.project,p.2.project)).foldl
        (fun s p=>s+p.2*p.1[i.val]!) s.project:=by
    induction l with
    | nil=>intro s; rfl
    | cons p l ih=>intro s; simp [ih]
  exact h 0

structure SevenRecordG (α:Type*) where
  H : Array α
  T : Array α
  M : Array α
  R : Array α
  N : Array α
  K : Array α
  MM : Array α
  NN : Array α
  RR : Array α
  KK : Array α
  A : Array α
  B : Array α
  O : Array α
  P : Array α
  F : Array α
  G : Array α
  FG : Array α
  Y : Array α
  residual : Array α
  d : α
  e : α
  w : α
  guard : α
  kap : α
  tau : α
  rho : α
  a : α
  xi : α

/-- The original seven_cone.py equations with their exact arithmetic
ordering. The two conventions differ only in a,xi,tau,rho and target inputs.
The coefficient-local product is the independently checked equivalent
nested pair order, not a regrouped convolution. -/
def sevenRecordG {α:Type*} [Add α] [Sub α] [Mul α] [OfNat α 0]
    [OfNat α 1] [OfNat α 2] [OfNat α 4] [Inhabited α]
    (input:Nat→α) (rat:ℚ→α) (cube:Bool):SevenRecordG α:=
  let x:=input
  let a:=if cube then x 5 else 1
  let xi:=if cube then x 38 else x 5
  let tau:=if cube then 1 else x 73
  let rho:=if cube then x 37 else x 74
  let h:=x 0; let b:=x 1; let j:=x 2; let k:=x 3; let v:=x 4
  let d:=h*rat (-1)*rat (4/3)
  let e:=(a-4*v)*rat (1/3)
  let w:=h*(v-e)+xi*rat (1/4)
  let H:Array α:=#[0,0,0,w,0,v,h,0,1]
  let T:Array α:=#[0,0,0,k,0,j,b,w+h*e+v*d,0,v+e,h+d,0,1]
  let guard:=w-h*e-v*d+2*d*e
  let low:=fun i:Nat=>#[0,x (i+2),x (i+1),0,x i]
  let upper:=fun i:Nat=>sevenAddG 9 [(H,x i),(low (i+1),1)]
  let old:=fun i:Nat=>sevenAddG 13 [(T,x i),(upper (i+1),1),(#[x (i+5)],1)]
  let M:=sevenAddG 13 [(T,1),(upper 6,1)]
  let R:=sevenAddG 9 [(H,1),(low 10,1)]
  let N:=upper 13; let K:=upper 17
  let kap:=x 21
  let prod:=sevenProdG tau rho
  let MM:=prod M M; let NN:=prod N N
  let RR:=prod R R; let KK:=prod K K
  let A:=sevenAddG 25 [(MM,1),(NN,rat (-1)),(sevenAddG 17 [(RR,1),(KK,rat (-1))],kap)]
  let B:=sevenAddG 21 [(prod M R,1),(prod N K,rat (-1))]
  let O:=old 23
  let F:=sevenAddG 25 [(A,1),(B,x 22),(O,1)]
  let P:=old 29
  let G:=sevenAddG 21 [(B,1),(P,1)]
  let FG:=prod F G
  let Y:=sevenAddG 45 [(FG,1),(T,x 35),(H,x 36)]
  let slots:Array Nat:=#[40,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,
    21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
  let res:=Array.ofFn (fun i:Fin 36=>Y[slots[i.val]!]!-x (i.val+(if cube then 39 else 37)))
  ⟨H,T,M,R,N,K,MM,NN,RR,KK,A,B,O,P,F,G,FG,Y,res,d,e,w,guard,kap,tau,rho,a,xi⟩

def sevenRawCone := sevenRecordG (RawOnly.input sevenConeOps) RawOnly.rat false
def sevenRawCube := sevenRecordG (RawOnly.input sevenCubeOps) RawOnly.rat true
def sevenMatchedCone := sevenRecordG (Matched.input sevenConeOps) Matched.rat false
def sevenMatchedCube := sevenRecordG (Matched.input sevenCubeOps) Matched.rat true

end
end ChapterSixVolume
