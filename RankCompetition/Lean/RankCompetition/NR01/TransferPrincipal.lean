module

public import RankCompetition.NR01.TransferBilinear

/-! When labels are fixed in an independent completion, every
term meeting a fixed label vanishes. The principal factorization on
the remaining labels is exact. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Coupling
open SpanCuts

variable {I V : Type*} [Fintype I] [Fintype V]
  (Q : Coupling I)

def principal (s : Finset I) : Coupling s where
  q := Q.block s
  symm i j := Q.symm i.val j.val
  diag i := Q.diag i.val
  nn i j := Q.nn i.val j.val

def restrict (F : V → I → ℝ) (W : Finset V) (s : Finset I) :=
  fun (x : W) (i : s) => F x.val i.val

variable {Q} {F : V → I → ℝ} {A : V → Finset I}
  {W : Finset V} {s : Finset I}

omit [Fintype V] in
lemma fixed_term (h : Q.graph.State A W s) (ha : ∀ x, mark F x ⊆ A x)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (i j) (ho : i ∉ s ∨ j ∉ s) : F x i * Q.q i j * F y j = 0 := by
  by_cases hi : F x i = 0
  · simp [hi]
  by_cases hj : F y j = 0
  · simp [hj]
  have hx' := ha x (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hy' := ha y (mem_filter.mpr ⟨mem_univ _,hj⟩)
  by_cases hq : Q.q i j = 0
  · simp [hq]
  have ht : j ∈ Q.graph.near i := mem_filter.mpr ⟨mem_univ _,Or.inr hq⟩
  have he : i = j := by
    rcases ho with ho|ho
    · exact h.free y hy i ((h.fixed x hx y hy i ho).mp hx') j hy' ht
    exact h.free x hx i hx' j ((h.fixed y hy x hx j ho).mp hy') ht
  rw [he,Q.diag,mul_zero,zero_mul]

omit [Fintype V] in
lemma restrict_eq (h : Q.graph.State A W s) (ha : ∀ x, mark F x ⊆ A x) :
    (Q.principal s).gram (restrict F W s) =
      (Q.gram F).submatrix (fun x : W => x.val) (fun y : W => y.val) := by
  ext x y
  rw [Matrix.submatrix_apply,gram_eq,gram_eq]
  let t := fun i j => F x.val i * Q.q i j * F y.val j
  have hh : ∑ i ∈ s, ∑ j ∈ s, t i j = ∑ i, ∑ j, t i j := by
    calc
      _ = ∑ i ∈ s, ∑ j, t i j := by
        refine sum_congr rfl fun i _ => sum_subset (subset_univ _) ?_
        exact fun j _ hj => fixed_term h ha x.property y.property i j (Or.inr hj)
      _ = _ := by
        refine sum_subset (subset_univ _) ?_
        exact fun i _ hi => sum_eq_zero fun j _ =>
          fixed_term h ha x.property y.property i j (Or.inl hi)
  change (∑ i : s, ∑ j : s, t i.val j.val) = ∑ i, ∑ j, t i j
  rw [← hh,sum_subtype s (fun _ => Iff.rfl) (fun i => ∑ j ∈ s, t i j)]
  exact sum_congr rfl fun i _ => (sum_subtype s (fun _ => Iff.rfl) (t i.val)).symm

lemma Model.restrict (h : Q.Model F) (hs : Q.graph.State A W s) (ha : ∀ x, mark F x ⊆ A x) :
    (Q.principal s).Model (Coupling.restrict F W s) := by
  refine ⟨fun x i => h.nonneg _ _,?_,?_,?_⟩
  · intro x
    rw [restrict_eq hs ha]
    exact h.zero _
  · intro x y hne
    rw [restrict_eq hs ha]
    exact h.positive _ _ (fun he => hne (Subtype.ext he))
  rw [restrict_eq hs ha]
  exact (Matrix.rank_submatrix_le _ _ _).trans h.low

end RankCompetition.NR01.Transfer.Coupling
