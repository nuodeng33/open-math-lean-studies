import SixBPhysicalOriginal
import SixTauGraphSemantics
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

@[simp] theorem Matched.meaning_rat {g:Array GraphOp} (q:ℚ) (x:ℕ→ℝ):
    (Matched.rat (g:=g) q).meaning x=(q:ℝ):=rfl
@[simp] theorem Matched.meaning_zero {g:Array GraphOp} (x:ℕ→ℝ):
    (0:Matched g).meaning x=0:=by change ((0:ℚ):ℝ)=0; norm_num
@[simp] theorem Matched.meaning_add {g:Array GraphOp} (a b:Matched g) (x:ℕ→ℝ):
    (a+b).meaning x=a.meaning x+b.meaning x:=rfl
@[simp] theorem Matched.meaning_sub {g:Array GraphOp} (a b:Matched g) (x:ℕ→ℝ):
    (a-b).meaning x=a.meaning x-b.meaning x:=rfl
@[simp] theorem Matched.meaning_mul {g:Array GraphOp} (a b:Matched g) (x:ℕ→ℝ):
    (a*b).meaning x=a.meaning x*b.meaning x:=rfl

theorem matched_foldl_meaning {g:Array GraphOp} {α:Type*} (l:List α)
    (f:α→Matched g) (s:Matched g) (x:ℕ→ℝ):
    (l.foldl (fun a i=>a+f i) s).meaning x =
      s.meaning x+(l.map fun i=>(f i).meaning x).sum := by
  induction l generalizing s with
  | nil=>simp
  | cons a l ih=>simp [ih,add_assoc]

theorem cv6_meaning {g:Array GraphOp} (A B:Array (Matched g)) (i:ℤ) (x:ℕ→ℝ):
    (cv6 A B i).meaning x =
      ((List.range A.size).map fun (r : ℕ)=>
        let j:=i-(r:ℤ)
        if 0≤j ∧ j<(B.size:ℤ) then A[r]!.meaning x*B[j.toNat]!.meaning x else 0).sum := by
  unfold cv6
  -- Accumulator equality is semantic rather than raw-node equality,
  -- so no claim that raw addition by zero creates identical nodes.
  generalize (List.range A.size)=l
  have hh:∀ s:Matched g,
    (l.foldl (fun s (r : ℕ)=>let j:=i-(r:ℤ); if 0≤j ∧ j<(B.size:ℤ) then s+A[r]!*B[j.toNat]! else s) s).meaning x
    =s.meaning x+(l.map fun (r : ℕ)=>let j:=i-(r:ℤ); if 0≤j ∧ j<(B.size:ℤ) then A[r]!.meaning x*B[j.toNat]!.meaning x else 0).sum := by
    induction l with
    | nil=>intro s; simp
    | cons a l ih=>
      intro s
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      split <;> simp [*,add_assoc]
  simpa using hh 0

/-- The four concrete array widths exhaust the original six equations.
These lemmas are universally quantified real coefficient identities;
only finite index choices are expanded. No sample polynomial inputs. -/
theorem product6_meaning_9_5 {g:Array GraphOp} (tau kap:Matched g)
    (a:Fin 9→Matched g) (b:Fin 5→Matched g) (k:Fin 14) (x:ℕ→ℝ):
    (product6 tau kap (Array.ofFn a) (Array.ofFn b) k.val).meaning x=
      slotConvolution (tau.meaning x) (kap.meaning x) (fun i=>(a i).meaning x) (fun j=>(b j).meaning x) k := by
  fin_cases k <;>
    norm_num [product6,cv6_meaning,evenParts,oddParts,slotConvolution,slotPairCoeff,
      Fin.sum_univ_succ,List.range_succ,List.map_append,List.getElem?_toArray,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  <;> ring

theorem product6_meaning_5_2 {g:Array GraphOp} (tau kap:Matched g)
    (a:Fin 5→Matched g) (b:Fin 2→Matched g) (k:Fin 7) (x:ℕ→ℝ):
    (product6 tau kap (Array.ofFn a) (Array.ofFn b) k.val).meaning x=
      slotConvolution (tau.meaning x) (kap.meaning x) (fun i=>(a i).meaning x) (fun j=>(b j).meaning x) k := by
  fin_cases k <;>
    norm_num [product6,cv6_meaning,evenParts,oddParts,slotConvolution,slotPairCoeff,
      Fin.sum_univ_succ,List.range_succ,List.map_append,List.getElem?_toArray,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  <;> ring

theorem product6_meaning_21_13 {g:Array GraphOp} (tau kap:Matched g)
    (a:Fin 21→Matched g) (b:Fin 13→Matched g) (k:Fin 34) (x:ℕ→ℝ):
    (product6 tau kap (Array.ofFn a) (Array.ofFn b) k.val).meaning x=
      slotConvolution (tau.meaning x) (kap.meaning x) (fun i=>(a i).meaning x) (fun j=>(b j).meaning x) k := by
  fin_cases k <;>
    norm_num [product6,cv6_meaning,evenParts,oddParts,slotConvolution,slotPairCoeff,
      Fin.sum_univ_succ,List.range_succ,List.map_append,List.getElem?_toArray,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  <;> ring

theorem product6_meaning_13_9 {g:Array GraphOp} (tau kap:Matched g)
    (a:Fin 13→Matched g) (b:Fin 9→Matched g) (k:Fin 22) (x:ℕ→ℝ):
    (product6 tau kap (Array.ofFn a) (Array.ofFn b) k.val).meaning x=
      slotConvolution (tau.meaning x) (kap.meaning x) (fun i=>(a i).meaning x) (fun j=>(b j).meaning x) k := by
  fin_cases k <;>
    norm_num [product6,cv6_meaning,evenParts,oddParts,slotConvolution,slotPairCoeff,
      Fin.sum_univ_succ,List.range_succ,List.map_append,List.getElem?_toArray,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  <;> ring

#print axioms product6_meaning_21_13
#print axioms product6_meaning_13_9
end
end ChapterSixVolume
