module

public import LogRank.EchoCylinder

/-! A fixed nonzero translation cannot carry many rows back
to the row set. Multiplicities of the original rows are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X]

def starts (f : X → Y → Bool) (v : Y → ℝ) :=
  univ.filter fun i => ∃ j, (bitMatrix f).row j - (bitMatrix f).row i = v

theorem mem_starts {v : Y → ℝ} {i : X} :
    i ∈ starts f v ↔ ∃ j, (bitMatrix f).row j - (bitMatrix f).row i = v := by
  simp [starts]

def space (f : X → Y → Bool) :=
  Submodule.span ℝ (Set.range (bitMatrix f).row)

omit [Fintype X] in
theorem diff_mem (f : X → Y → Bool) (i j : X) :
    (bitMatrix f).row j - (bitMatrix f).row i ∈ space f :=
  Submodule.sub_mem _ (Submodule.subset_span ⟨j,rfl⟩) (Submodule.subset_span ⟨i,rfl⟩)

variable [Fintype Y]

def locus (v : Y → ℝ) := univ.filter fun j => v j ≠ 0

omit [Fintype X] in
theorem exposed {v : Y → ℝ} (hv : v ∈ space f) (hn : v ≠ 0) :
    Exposes (bitMatrix (Function.swap f)) univ (locus v) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  exact ⟨v,hv,⟨j,mem_univ _,hj⟩,fun j h h' => mem_filter.mpr ⟨h,h'⟩⟩

theorem shift (hs : Stable f d (a+1)) (hr : 2 ≤ (bitMatrix f).rank)
    {v : Y → ℝ} (hn : v ≠ 0) :
    (starts f v).card * (bitMatrix f).rank^a ≤ Fintype.card X := by
  by_cases hh : (starts f v).Nonempty
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨j,hj⟩ := mem_starts.mp hi
    have hv : v ∈ space f := hj ▸ diff_mem f i j
    refine prescribed hs hr (exposed hv hn) (fun y => decide (v y < 0)) ?_
    intro x hx y hy
    obtain ⟨z,hz⟩ := mem_starts.mp hx
    have he : v y = (bitMatrix f) z y - (bitMatrix f) x y := congrFun hz.symm _
    have hn' : v y ≠ 0 := (mem_filter.mp hy).2
    cases hz' : f z y <;> cases hx' : f x y <;>
      simp [he,hz',hx'] at hn' ⊢
  simp [not_nonempty_iff_eq_empty.mp hh]

end LogRank.Echo
