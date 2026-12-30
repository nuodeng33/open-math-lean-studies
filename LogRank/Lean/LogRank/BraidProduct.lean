module

public import LogRank.BraidSelect

/-! A product of two affine row scores lies in the quadratic span.
Its nonzero set, whenever nonempty, has a uniform mass lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

def forms (f : X → Y → Bool) (d : ℕ) :=
  Submodule.span ℝ (Set.range (features (Function.swap f) d).col)

theorem constant (f : X → Y → Bool) (c : ℝ) : (fun _ : Y => c) ∈ forms f d := by
  have h : (features (Function.swap f) d).col (fun _ => none) ∈ forms f d :=
    Submodule.subset_span (Set.mem_range_self _)
  convert (forms f d).smul_mem c h using 1
  ext y
  simp [Matrix.col_apply]

theorem letter (f : X → Y → Bool) (i : X) : (bitMatrix f).row i ∈ forms f 1 := by
  apply Submodule.subset_span
  refine ⟨fun _ => some i,?_⟩
  ext y
  simp [Matrix.col_apply,Function.swap]

theorem multiply (hv : v ∈ forms f 1) (hw : w ∈ forms f 1) :
    v*w ∈ forms f 2 := by
  induction hv using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (forms f 2).zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact (forms f 2).add_mem ha hb
  | smul t a _ ha => rw [smul_mul_assoc]; exact (forms f 2).smul_mem _ ha
  | mem a ha =>
    obtain ⟨p,rfl⟩ := ha
    induction hw using Submodule.span_induction with
    | zero => rw [mul_zero]; exact (forms f 2).zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact (forms f 2).add_mem ha hb
    | smul t a _ ha => rw [mul_smul_comm]; exact (forms f 2).smul_mem _ ha
    | mem b hb =>
      obtain ⟨q,rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨![p 0,q 0],?_⟩
      ext y
      simp [Matrix.col_apply,Fin.prod_univ_two]

variable [Fintype X] [Fintype Y]

theorem content (hc : Stable f d a) (ha : 0 < a) (hv : v ∈ forms f d) (hn : v ≠ 0) :
    Fintype.card Y ≤ ((bitMatrix f).rank+1)^d * (locus v).card := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  have he : Exposes (features (Function.swap f) d) univ (locus v) :=
    ⟨v,hv,⟨y,mem_univ _,hy⟩,fun _ h h' => mem_filter.mpr ⟨h,h'⟩⟩
  have h := (hc.exposed_swap ha he).trans
    (Nat.mul_le_mul_left _ (features_rank (Function.swap f) d))
  rwa [swap_rank,mul_comm] at h

end LogRank.Braid
