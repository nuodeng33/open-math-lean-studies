module

public import LogRank.SampleDescription

/-! The missing values in the training columns are shared real
parameters. An erased test entry is replaced by zero both in the target
and in the corresponding row of its dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample
open Finset Matrix MvPolynomial

variable {X Y : Type} {r n q L : ℕ}

def square (f : X → Y → Bool) (u : Fin r → X) (v : Fin r → Y) :=
  (bitMatrix f).submatrix u v

def patchEntry (M : Matrix (Fin r) (Fin r) ℝ) (E : Finset (Fin r × Fin r))
    (j l : Fin r) : MvPolynomial ↥E ℝ :=
  if h : (j,l) ∈ E then MvPolynomial.X ⟨(j,l),h⟩ else C (M j l)

def pivot (P : Finset (Fin r)) (l : Fin P.card) : ↥P :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm l

def design (M : Matrix (Fin r) (Fin r) ℝ) (z : Description r n L)
    (i : Fin n) : Matrix (Fin r) (Fin z.2.1.card) (MvPolynomial ↥z.2.2.val ℝ) :=
  Matrix.of fun j l => if j ∈ mask z.2.2.val (z.1 i) then 0 else
    patchEntry M z.2.2.val j (pivot z.2.1 l).val

theorem design_degree (M : Matrix (Fin r) (Fin r) ℝ) (z : Description r n L)
    (i : Fin n) (j : Fin r) (l : Fin z.2.1.card) :
    (design M z i j l).totalDegree ≤ 1 := by
  rw [design,of_apply]
  split
  · simp
  unfold patchEntry
  split <;> simp

theorem patch_value (M A : Matrix (Fin r) (Fin r) ℝ)
    (E : Finset (Fin r × Fin r))
    (j l : Fin r) (he : (j,l) ∉ E → A j l = M j l) :
    eval (fun z : ↥E => A z.val.1 z.val.2) (patchEntry M E j l) = A j l := by
  unfold patchEntry
  split
  · rw [eval_X]
  · rw [eval_C]
    exact (he (by assumption)).symm

theorem design_match (f : X → Y → Bool) (u : Fin r → X) (v w : Fin r → Y)
    (z : Description r n L) (hz : Described (square f u v) q z)
    (h : ∀ j ∉ Set.range z.1, v j = w j) :
    Ridge.Match (fun i => observed f u (mask z.2.2.val (z.1 i)))
      (design (square f u w) z) (v ∘ z.1) := by
  obtain ⟨_,hp,_,A,ha,he⟩ := hz
  let P := z.2.1
  let E := z.2.2.val
  let p := (Subtype.val : ↥P → Fin r) ∘ pivot P
  have hs : Set.range (A.col ∘ p) = Set.range (A.col ∘ (Subtype.val : ↥P → Fin r)) := by
    change Set.range ((A.col ∘ (Subtype.val : ↥P → Fin r)) ∘ pivot P) = _
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm.surjective.range_comp _
  let x (a : ↥E) := A a.val.1 a.val.2
  have hc (j : Fin r) (l : Fin P.card) :
      eval x (patchEntry (square f u w) E j (p l)) = A j (p l) := by
    refine patch_value _ _ _ _ _ (fun hj => ?_)
    rw [he j _ hj,square,square,submatrix_apply,submatrix_apply,h (p l) (hp _ (pivot P l).property)]
  refine ⟨x,fun i => ?_⟩
  have hm : A.col (z.1 i) ∈ Submodule.span ℝ (Set.range (A.col ∘ p)) := by
    rw [hs,ha]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  refine ⟨b,?_⟩
  funext j
  rw [mulVec,dotProduct_comm]
  by_cases hj : j ∈ mask E (z.1 i)
  · change j ∈ mask z.2.2.val (z.1 i) at hj
    simp [Ridge.dictionary,design,hj,dotProduct,observed,masked]
  have he' := he j (z.1 i) (fun hj' => hj (mem_filter.mpr ⟨mem_univ _,hj'⟩))
  have hh : (∑ l, b l * A j (p l)) = A j (z.1 i) := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Matrix.col_apply] using congrFun hb j
  have hobs : observed f u (mask E (z.1 i)) ((v ∘ z.1) i) j =
      square f u v j (z.1 i) := by
    simp [observed,masked,hj,square]
  change (∑ l, b l * Ridge.dictionary (design (square f u w) z i) x j l) =
    observed f u (mask E (z.1 i)) ((v ∘ z.1) i) j
  rw [hobs,← he',← hh]
  apply sum_congr rfl
  intro l _
  congr 1
  change j ∉ mask z.2.2.val (z.1 i) at hj
  rw [Ridge.dictionary,Matrix.map_apply,design,of_apply,ite_eq_right hj]
  exact hc j l

end LogRank.Sample
