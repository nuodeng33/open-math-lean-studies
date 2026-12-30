import KSFinalResidual

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family

open Polynomial

variable [Invertible (2:K)] [DecidableEq I] [Fintype I] [Nontrivial A]
    (F : Family K I A) (J : Adjoint K A) (L : A →ₗ[K] K)
    (hc : ∀ x y, L (x*y)=L (y*x))
    (hf : ∀ i, J.ρ (F.E i) = F.E i) (hj : ∀ x, L (J.ρ x) = L x)
    (hw : ∀ (flip neg : Bool), Nonempty (Companion F J flip neg))
include hc hf hj hw

theorem spectrum_full (k : Fin (Fintype.card I+1)) :
    ∃ z : A, z ≠ 0 ∧ J.mask z = z ∧
      (F.response L * J.mask) z = signLevel K (Fintype.card I) k.val • z ∧ F.proj L z = 0 := by
  have hle : k.val ≤ (Finset.univ : Finset I).card := by rw [Finset.card_univ];omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨x⟩ := hw (oddLane s) false
  obtain ⟨y⟩ := hw (oddLane s) true
  rw [← hs]
  rcases F.mask_visible J x y s with h|h
  · exact ⟨_,h,F.residual J L hc hf hj s x⟩
  · exact ⟨_,h,F.residual J L hc hf hj s y⟩

theorem degree_barrier [Nonempty I] [CharZero K] (hl : L 1 ≠ 0) (p : Polynomial K)
    (hp : aeval (F.response L * J.mask) p * J.mask = F.proj L) :
    Fintype.card I + 1 ≤ p.natDegree := by
  have hne : F.proj L ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    have hh := F.proj_letter L hc hl i
    rw [h,LinearMap.zero_apply] at hh
    exact (F.isUnit i).ne_zero hh.symm
  have hr := degree_lower _ _ _ hne _ (signLevel_injective (K := K) (Fintype.card I))
    (F.spectrum_full J L hc hf hj hw) p hp
  rw [Fintype.card_fin] at hr
  exact hr

end Family
end
end KSFinal
