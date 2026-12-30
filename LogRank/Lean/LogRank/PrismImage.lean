module

public import LogRank.PrismSpectrum

/-! A shift changes a Fourier coefficient by a sign. A linear pullback
can merge frequencies, so its support lies in the adjoint image. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Matrix
open scoped Classical
open LogRankConjecture LogRank.Fork

variable {n : ℕ}

theorem spec_image (f : Cube n → Bool) (P A : Cube n →ₗ[ZMod 2] Cube n)
    (h : ∀ x g, (walsh n).char (P x) g = (walsh n).char x (A g)) (s : Cube n) :
    spec (fun x => f (s + A x)) ⊆ (spec f).image P := by
  intro y hy
  by_contra hn
  have hz (x) (hx : x ∈ spec f) :
      (∑ g, (walsh n).char y g * (walsh n).char (P x) g) = 0 := by
    have hne : y ≠ P x := fun he => hn (mem_image.mpr ⟨x,hx,he.symm⟩)
    rw [(walsh n).gram,ite_eq_right hne]
  have hsum : (∑ g, (walsh n).char y g * scalar f (s + A g) ()) = 0 := by
    simp_rw [rebuild f,char_add,← h,Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    calc
      _ = ((walsh n).char x s * fourier (walsh n) (scalar f) x ()) *
          ∑ g, (walsh n).char y g * (walsh n).char (P x) g := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hz x hx,mul_zero]
  apply (mem_filter.mp hy).2
  funext l
  cases l
  change (Fintype.card (Cube n):ℝ)⁻¹ *
    (∑ g, (walsh n).char y g * scalar f (s + A g) ()) = 0
  rw [hsum,mul_zero]

end LogRank.Prism
