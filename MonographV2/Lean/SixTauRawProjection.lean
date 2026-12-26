import SixTauGraphSemanticsBase
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
/-
Insert after sixTauMatched, before sixTau_checked_end_ids.
No real-valued closures or proof fields in RawOnly. Only exact Option
RawSymbol arithmetic and the original checked graph lookup.
-/
set_option linter.unusedSimpArgs false

structure RawOnly (g : Array GraphOp) where
  code : Option RawSymbol
deriving DecidableEq

def RawOnly.rat {g:Array GraphOp} (q:ℚ):RawOnly g:=⟨some (.scalar q)⟩
def RawOnly.input (g:Array GraphOp) (i:ℕ):RawOnly g:=⟨(findOp g (.input i)).map RawSymbol.node⟩
def RawOnly.bin {g:Array GraphOp}
    (o:Array GraphOp→RawSymbol→RawSymbol→Option RawSymbol) (a b:RawOnly g):RawOnly g :=
  ⟨do let x←a.code; let y←b.code; o g x y⟩
instance {g:Array GraphOp} (n:ℕ):OfNat (RawOnly g) n:=⟨RawOnly.rat (n:ℚ)⟩
instance {g:Array GraphOp}:Inhabited (RawOnly g):=⟨0⟩
instance {g:Array GraphOp}:Add (RawOnly g):=⟨RawOnly.bin rawAdd⟩
instance {g:Array GraphOp}:Sub (RawOnly g):=⟨RawOnly.bin rawSub⟩
instance {g:Array GraphOp}:Mul (RawOnly g):=⟨RawOnly.bin rawMul⟩

def Matched.project {g:Array GraphOp} (a:Matched g):RawOnly g:=⟨a.raw⟩
@[simp] theorem project_rat {g:Array GraphOp} (q:ℚ): (Matched.rat (g:=g) q).project=RawOnly.rat q:=rfl
@[simp] theorem project_input (g:Array GraphOp) (i:ℕ): (Matched.input g i).project=RawOnly.input g i:=rfl
@[simp] theorem project_nat {g:Array GraphOp} (n:ℕ): ((OfNat.ofNat n:Matched g)).project=(OfNat.ofNat n:RawOnly g):=rfl
@[simp] theorem project_zero {g:Array GraphOp} : (Matched.project (0:Matched g))=(0:RawOnly g) := rfl
@[simp] theorem project_one {g:Array GraphOp} : (Matched.project (1:Matched g))=(1:RawOnly g) := rfl
@[simp] theorem project_two {g:Array GraphOp} : (Matched.project (2:Matched g))=(2:RawOnly g) := rfl
@[simp] theorem project_three {g:Array GraphOp} : (Matched.project (3:Matched g))=(3:RawOnly g) := rfl
@[simp] theorem project_add {g:Array GraphOp} (a b:Matched g): (a+b).project=a.project+b.project:=rfl
@[simp] theorem project_sub {g:Array GraphOp} (a b:Matched g): (a-b).project=a.project-b.project:=rfl
@[simp] theorem project_mul {g:Array GraphOp} (a b:Matched g): (a*b).project=a.project*b.project:=rfl

@[simp] theorem project_get {g:Array GraphOp} (A:Array (Matched g)) (i:ℕ):
    A[i]!.project=(A.map Matched.project)[i]!:=by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases hi:A[i]? <;> rfl

@[simp] theorem project_set {g:Array GraphOp} (A:Array (Matched g)) (i:ℕ) (a:Matched g):
    (A.set! i a).map Matched.project=(A.map Matched.project).set! i a.project:=by
  simp

theorem project_list_fold {α β ι:Type*} (p:α→β) (f:α→ι→α) (f':β→ι→β)
    (h:∀ a i,p (f a i)=f' (p a) i) (l:List ι) (a:α):
    p (l.foldl f a)=l.foldl f' (p a):=by
  induction l generalizing a with
  | nil=>rfl
  | cons i l ih=>simp [ih,h]

def rawEven {g:Array GraphOp} (A:Array (RawOnly g)):Array (RawOnly g):=
  ((List.range ((A.size+1)/2)).map (fun (i:ℕ)=>A[2*i]!)).toArray
def rawOdd {g:Array GraphOp} (A:Array (RawOnly g)):Array (RawOnly g):=
  ((List.range (A.size/2)).map (fun (i:ℕ)=>A[2*i+1]!)).toArray

@[simp] theorem project_even {g:Array GraphOp} (A:Array (Matched g)):
    (evenParts A).map Matched.project=rawEven (A.map Matched.project):=by
  simp [evenParts,rawEven,List.map_map,Function.comp_def]
@[simp] theorem project_odd {g:Array GraphOp} (A:Array (Matched g)):
    (oddParts A).map Matched.project=rawOdd (A.map Matched.project):=by
  simp [oddParts,rawOdd,List.map_map,Function.comp_def]

def rawCv6 {g:Array GraphOp} (A B:Array (RawOnly g)) (i:ℤ):RawOnly g:=
  (List.range A.size).foldl (fun (s:RawOnly g) (r:ℕ)=>
    let j:=i-(r:ℤ)
    if 0≤j ∧ j<(B.size:ℤ) then s+A[r]!*B[j.toNat]! else s) 0

@[simp] theorem project_cv {g:Array GraphOp} (A B:Array (Matched g)) (i:ℤ):
    (cv6 A B i).project=rawCv6 (A.map Matched.project) (B.map Matched.project) i:=by
  unfold cv6 rawCv6
  simp only [Array.size_map]
  apply project_list_fold
  intro s r
  split <;> simp [*]

def rawProduct6 {g:Array GraphOp} (tau kap:RawOnly g) (A B:Array (RawOnly g)) (n:ℕ):RawOnly g:=
  let p:ℤ:=(n/2:ℕ)
  let a:=rawEven A; let b:=rawOdd A; let c:=rawEven B; let d:=rawOdd B
  if n%2=1 then rawCv6 a d p+rawCv6 b c p
  else rawCv6 a c p+tau*rawCv6 b d (p-1)+kap*rawCv6 b d p

@[simp] theorem project_product {g:Array GraphOp} (tau kap:Matched g) (A B:Array (Matched g)) (n:ℕ):
    (product6 tau kap A B n).project=rawProduct6 tau.project kap.project (A.map Matched.project) (B.map Matched.project) n:=by
  unfold product6 rawProduct6; split <;> simp [*]

def rawAddScaled6 {g:Array GraphOp} (A B:Array (RawOnly g)) (t:RawOnly g):Array (RawOnly g):=
  (List.range B.size).foldl (fun a i=>a.set! i (a[i]!+B[i]!*t)) A

@[simp] theorem project_addScaled {g:Array GraphOp} (A B:Array (Matched g)) (t:Matched g):
    (addScaled6 A B t).map Matched.project=rawAddScaled6 (A.map Matched.project) (B.map Matched.project) t.project:=by
  unfold addScaled6 rawAddScaled6
  simp only [Array.size_map]
  apply project_list_fold
  intro a i
  simp

theorem project_quot_fold {g:Array GraphOp} (tau kap:Matched g) (Y G F:Array (Matched g)) (steps:List ℕ):
    (steps.foldl (fun F k=>let i:=32-k; F.set! (i-12) (Y[i]!-product6 tau kap F G i)) F).map Matched.project=
    steps.foldl (fun F k=>let i:=32-k; F.set! (i-12) ((Y.map Matched.project)[i]!-rawProduct6 tau.project kap.project F (G.map Matched.project) i)) (F.map Matched.project):=by
  apply project_list_fold
  intro a i
  simp

theorem project_Y_fold {g:Array GraphOp} (slots:Array ℕ) (Y:Array (Matched g)) (y:ℕ→Matched g) (steps:List ℕ):
    (steps.foldl (fun Y i=>Y.set! slots[i]! (y (i+1))) Y).map Matched.project=
    steps.foldl (fun Y i=>Y.set! slots[i]! ((y (i+1)).project)) (Y.map Matched.project):=by
  apply project_list_fold
  intro a i
  simp

@[simp] theorem project_ite {g:Array GraphOp} (p:Prop) [Decidable p] (a b:Matched g):
    (if p then a else b).project=if p then a.project else b.project:=by split <;> rfl

def sixTauRaw : Array (RawOnly sixTauOps) :=
  let x:=fun i=>RawOnly.input sixTauOps i
  let y:=fun i=>RawOnly.input sixTauOps (12+i)
  let g:=x 0; let r6:=x 1; let n4:=x 2; let n2:=x 3; let n0:=x 4
  let lam:=x 5; let s:=x 6; let q:=x 7; let v:=x 8; let r5:=x 9; let n1:=x 10
  let tau:=x 11; let xi:=y 0; let kap:=y 25
  let half:=RawOnly.rat (g:=sixTauOps) (1/2)
  let third:=RawOnly.rat (g:=sixTauOps) (1/3)
  let prod:=rawProduct6 tau kap
  let Y:Array (RawOnly sixTauOps):=((Array.replicate 33 0).set! 32 1).set! 29 1
  let Y:=Y.set! 27 xi
  let slots:Array ℕ:=#[28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
  let Y:=(List.range 24).foldl (fun Y i=>Y.set! slots[i]! (y (i+1))) Y
  let d:=RawOnly.rat (g:=sixTauOps) (-3)*half
  let e:=(1-3*v)*half
  let z:=v+xi*third-e
  let h:=z-e-v*d+2*d*e
  let H:Array (RawOnly sixTauOps):=#[0,0,0,z,0,v,1,0,1]
  let L:Array (RawOnly sixTauOps):=#[0,e,d,0,1]
  let T:=Array.ofFn (fun i:Fin 13=>prod H L i.val)
  let gh:=g-T[8]!
  let A:=r6-T[6]!-gh
  let B:=r5-T[5]!-v*gh
  let T:=rawAddScaled6 T (#[0,0]++L) A
  let T:=rawAddScaled6 T (Array.ofFn fun i:Fin 6=>prod L #[0,1] i.val) B
  let T:=T.set! 3 (T[3]!-lam*h)
  let G:=rawAddScaled6 T H gh
  let G:=(((G.set! 0 n0).set! 1 n1).set! 2 n2).set! 4 n4
  let F:Array (RawOnly sixTauOps):=(List.range 20).foldl (fun F k=>
    let i:=32-k
    F.set! (i-12) (Y[i]!-prod F G i)) (Array.replicate 21 0)
  let W:=Array.ofFn (fun i:Fin 13=>Y[i.val]!-prod F G i.val)
  let a:=W[12]!; let c:=W[8]!-a*T[8]!
  let out:=#[11,10,9,7,6,5,3].map (fun i:ℕ=>W[i]!-a*T[i]!-(if i≤8 then c*H[i]! else 0))
  let J:=rawAddScaled6 T L q
  let D:=rawAddScaled6 H L s
  let resid:=fun J D w wh (i:ℕ)=>((F[i]!-prod J D i)-(if i≤12 then w*T[i]! else 0))-(if i≤8 then wh*H[i]! else 0)
  /- Python residual only subtracts these terms when the condition holds.
     Subtracting scalar 0 is the same original Node simplification. -/
  let J:=rawAddScaled6 J H (resid J D 0 0 16)
  let D:=D.set! 2 (D[2]!+resid J D 0 0 14)
  let D:=D.set! 1 (D[1]!+resid J D 0 0 13)
  let w:=resid J D 0 0 12
  let J:=J.set! 2 (J[2]!+resid J D w 0 10)
  let J:=J.set! 1 (J[1]!+resid J D w 0 9)
  let wh:=resid J D w 0 8
  out++#[11,7,6,5,3].map (resid J D w wh)


theorem project_Y_actual (slots:Array ℕ) (Y:Array (Matched sixTauOps)) (steps:List ℕ) :
    (steps.foldl (fun Y i=>Y.set! slots[i]! (Matched.input sixTauOps (12+(i+1)))) Y).map Matched.project =
      steps.foldl (fun Y i=>Y.set! slots[i]! (RawOnly.input sixTauOps (12+(i+1)))) (Y.map Matched.project) := by
  apply project_list_fold
  intro a i
  simp

theorem sixTau_project_raw :
    sixTauMatched.map Matched.project=sixTauRaw:=by
  simp only [sixTauMatched,sixTauRaw,project_quot_fold,project_Y_fold,project_Y_actual,project_input,project_rat,project_zero,project_one,project_two,project_three,project_add,project_sub,project_mul,project_get,project_set,project_addScaled,project_product,project_ite,Array.map_ofFn,Array.map_replicate,Array.map_append,Array.map_map,List.map_toArray,List.map_map,List.map_cons,List.map_nil,Function.comp_def]


#print axioms sixTau_project_raw
end
end ChapterSixVolume
