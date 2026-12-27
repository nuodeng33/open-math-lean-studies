import SixArrayMeaning
import SixTauRawProjection
import SevenVectorDecode
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Exactly the per-slot contribution in seven_cone.py's nested loops.
Odd-odd contributes tau or rho to distinct slots, never both.
The order tau*(u*v), rho*(u*v) preserves original DAG lookup order. -/
def sevenPairG {α:Type*} [Mul α] [OfNat α 0] (tau rho u v:α) (i j k:ℕ):α:=
  if i%2=1 ∧ j%2=1 then
    if k=i+j then tau*(u*v) else if k+2=i+j then rho*(u*v) else 0
  else if k=i+j then u*v else 0

def sevenCoeffG {α:Type*} [Add α] [Mul α] [OfNat α 0] [Inhabited α]
    (tau rho:α) (A B:Array α) (k:ℕ):α:=
  (List.ofFn fun i:Fin A.size=>i).foldl (fun s i=>
    (List.ofFn fun j:Fin B.size=>j).foldl (fun t j=>
      t+sevenPairG tau rho A[i.val]! B[j.val]! i.val j.val k) s) 0

def sevenProdG {α:Type*} [Add α] [Mul α] [OfNat α 0] [Inhabited α]
    (tau rho:α) (A B:Array α):Array α:=
   Array.ofFn (fun k:Fin (A.size+B.size-1)=>sevenCoeffG tau rho A B k.val)

theorem sevenPairG_meaning {g:Array GraphOp} (tau rho u v:Matched g) (i j k:ℕ) (x:ℕ→ℝ):
    (sevenPairG tau rho u v i j k).meaning x=
      slotPairCoeff (tau.meaning x) (rho.meaning x) (u.meaning x) (v.meaning x) i j k:=by
  unfold sevenPairG slotPairCoeff
  split <;> rename_i h
  · by_cases hk:k=i+j
    · simp [hk]; ring
    · by_cases hr:k+2=i+j <;> simp [hk,hr]
      · ring
  · by_cases hk:k=i+j <;> simp [hk]

theorem sevenCoeffG_meaning {g:Array GraphOp} (tau rho:Matched g)
    (A B:Array (Matched g)) (k:ℕ) (x:ℕ→ℝ):
    (sevenCoeffG tau rho A B k).meaning x=
      ∑ i:Fin A.size,∑ j:Fin B.size,
        slotPairCoeff (tau.meaning x) (rho.meaning x) (A[i.val]!.meaning x) (B[j.val]!.meaning x) i.val j.val k:=by
  let f:=fun (i:Fin A.size) (j:Fin B.size)=>sevenPairG tau rho A[i.val]! B[j.val]! i.val j.val k
  let row:=fun (i:Fin A.size) (s:Matched g)=>
    (List.ofFn fun j:Fin B.size=>j).foldl (fun t j=>t+f i j) s
  let R:=fun i:Fin A.size=>∑ j:Fin B.size,(f i j).meaning x
  have hr:∀ i s,(row i s).meaning x=s.meaning x+R i:=by
    intro i s
    unfold row R
    rw [matched_foldl_meaning]
    simp [List.map_ofFn,List.sum_ofFn]
  have h:∀ (l:List (Fin A.size)) (s:Matched g),
    (l.foldl (fun s i=>row i s) s).meaning x=s.meaning x+(l.map R).sum:=by
    intro l
    induction l with
    | nil=>intro s; simp
    | cons i l ih=>intro s; simp [ih,hr,add_assoc]
  change ((List.ofFn fun i:Fin A.size=>i).foldl (fun s i=>row i s) 0).meaning x=_
  rw [h]
  simp only [Matched.meaning_zero,zero_add,List.map_ofFn,List.sum_ofFn,Function.comp_apply,R,f,sevenPairG_meaning]

@[simp] theorem project_sevenPairG {g:Array GraphOp} (tau rho u v:Matched g) (i j k:ℕ):
    (sevenPairG tau rho u v i j k).project=
      sevenPairG tau.project rho.project u.project v.project i j k:=by
  unfold sevenPairG
  split <;> simp [project_ite]

/-- The exact finite enumeration by Fin.val is the same ordered Python
enumeration range; use this to eliminate dependent casts in map projection. -/
private theorem sevenValList (n : ℕ) :
    List.ofFn (fun i : Fin n => i.val) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.range_succ_eq_map]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [← ih, List.map_ofFn]
    rfl

private theorem sevenFoldFinNat {α : Type*} (n : ℕ) (f : α → ℕ → α) (s : α) :
    (List.ofFn fun i : Fin n => i).foldl (fun t i => f t i.val) s =
      (List.range n).foldl f s := by
  have hm : (List.ofFn fun i : Fin n => i).map (fun i : Fin n => i.val) = List.range n := by
    rw [List.map_ofFn]
    change List.ofFn (fun i : Fin n => i.val) = List.range n
    exact sevenValList n
  rw [← hm, List.foldl_map]

/-- Identical ordered accumulation, expressed with Nat indices only.
The raw and Matched versions can now use the same concrete list. -/
theorem sevenCoeffG_eq_range {α : Type*} [Add α] [Mul α] [OfNat α 0] [Inhabited α]
    (tau rho : α) (A B : Array α) (k : ℕ) :
    sevenCoeffG tau rho A B k =
      (List.range A.size).foldl (fun s i =>
        (List.range B.size).foldl (fun t j =>
          t + sevenPairG tau rho A[i]! B[j]! i j k) s) 0 := by
  unfold sevenCoeffG
  let row (s : α) (i : ℕ) := (List.range B.size).foldl (fun t j =>
    t + sevenPairG tau rho A[i]! B[j]! i j k) s
  have hrow : (fun (s : α) (i : Fin A.size) =>
      (List.ofFn fun j : Fin B.size => j).foldl (fun t j =>
        t + sevenPairG tau rho A[i.val]! B[j.val]! i.val j.val k) s) =
      (fun (s : α) (i : Fin A.size) => row s i.val) := by
    funext s i
    exact sevenFoldFinNat B.size (fun t j => t + sevenPairG tau rho A[i.val]! B[j]! i.val j k) s
  rw [hrow]
  exact sevenFoldFinNat A.size row 0

@[simp] theorem project_sevenCoeffG {g:Array GraphOp} (tau rho:Matched g) (A B:Array (Matched g)) (k:ℕ):
    (sevenCoeffG tau rho A B k).project=
      sevenCoeffG tau.project rho.project (A.map Matched.project) (B.map Matched.project) k:=by
  simp only [sevenCoeffG_eq_range,Array.size_map]
  apply project_list_fold
  intro s i
  apply project_list_fold
  intro t j
  simp

@[simp] theorem project_sevenProdG {g:Array GraphOp} (tau rho:Matched g) (A B:Array (Matched g)):
    (sevenProdG tau rho A B).map Matched.project=
      sevenProdG tau.project rho.project (A.map Matched.project) (B.map Matched.project):=by
  unfold sevenProdG
  rw [Array.map_ofFn]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn,Function.comp_apply,project_sevenCoeffG]

theorem sevenProdG_meaning {g:Array GraphOp} {n m:ℕ} (tau rho:Matched g)
    (A B:Array (Matched g)) (ha:A.size=n) (hb:B.size=m) (x:ℕ→ℝ):
    (sevenProdG tau rho A B).size=n+m-1 ∧
    meaningVec (n:=n+m-1) (sevenProdG tau rho A B) x=
      (fun k:Fin (n+m-1)=>convCoeff (tau.meaning x) (rho.meaning x)
        (meaningVec (n:=n) A x) (meaningVec (n:=m) B x) k.val):=by
  subst n
  subst m
  refine ⟨by simp [sevenProdG],?_⟩
  funext k
  unfold meaningVec sevenProdG convCoeff
  rw [Array.getElem!_eq_getD,array_getD_ofFn_fin]
  exact sevenCoeffG_meaning tau rho A B k.val x

#print axioms sevenCoeffG_meaning
#print axioms sevenProdG_meaning
end
end ChapterSixVolume
