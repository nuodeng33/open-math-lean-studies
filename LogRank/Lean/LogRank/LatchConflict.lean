module

public import LogRank.LatchKernel

/-! If one affine function has two different slopes in the same bit
on large sets, the bit belongs to a fixed sum of small spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

variable [Fintype Y]

def conflict (f : X → Y → Bool) (A B : Finset Y) (n : ℕ) :=
  loss f A n ⊔ loss f B n ⊔ Submodule.span ℝ ({1} : Set (Y → ℝ))

def Agrees (f : X → Y → Bool) (x : X) (A : Finset Y) (n : ℕ)
    (v : Y → ℝ) (s : ℝ) :=
  ∃ c : ℝ, n*(A.filter fun y => v y ≠ s*bitMatrix f x y+c).card ≤ Fintype.card Y

theorem member {v : Y → ℝ} {s : ℝ} (hv : v ∈ forms f 1)
    (h : Agrees f x A n v s) :
    ∃ c : ℝ, v - s • (bitMatrix f).row x - c • (1 : Y → ℝ) ∈ loss f A n := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,Submodule.subset_span ⟨?_,?_⟩⟩
  · exact (forms f 1).sub_mem ((forms f 1).sub_mem hv
      ((forms f 1).smul_mem _ (letter f x))) ((forms f 1).smul_mem _ (constant f 1))
  apply le_trans _ hc
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨h₀,h₁⟩ := mem_inter.mp hy
  refine mem_filter.mpr ⟨h₀,fun he => (mem_filter.mp h₁).2 ?_⟩
  simp [he]

theorem same {v : Y → ℝ} {s t : ℝ}
    (hi : (bitMatrix f).row x ∉ conflict f A B n)
    (hv : v ∈ forms f 1) (hA : Agrees f x A n v s) (hB : Agrees f x B n v t) : s = t := by
  obtain ⟨c,hc⟩ := member hv hA
  obtain ⟨e,he⟩ := member hv hB
  by_contra hn
  apply hi
  have hh : (s-t) • (bitMatrix f).row x ∈ conflict f A B n := by
    let U := loss f A n ⊔ loss f B n
    have hv' := U.sub_mem (Submodule.mem_sup_right he) (Submodule.mem_sup_left hc)
    have hu : (e-c) • (1 : Y → ℝ) ∈ Submodule.span ℝ ({1} : Set (Y → ℝ)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    unfold conflict
    apply Submodule.mem_sup.mpr
    refine ⟨_,hv',_,hu,?_⟩
    ext y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have ht := (conflict f A B n).smul_mem (s-t)⁻¹ hh
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr hn)] at ht

end LogRank.Latch
