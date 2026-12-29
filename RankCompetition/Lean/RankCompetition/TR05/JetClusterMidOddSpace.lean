module

public import RankCompetition.TR05.JetClusterMidOddTotals

/-!
Compare the remaining rectangle in each row with the two incoming costs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

theorem small (q s : ℕ) (i : Fin A) : size q s i ≤ q+1 := by
  unfold size
  split <;> omega

namespace Fits

variable {P : Flights A} {H : Bounds A q s} (D : Fits H P)

include D in
theorem room (i : Fin A) :
    A*q+s-size q s (H.rotate i) + size q s i ^ 2 + bill P (H.rotate i) ≤
    (2*q+1-size q s (H.rotate i))*(2*q+A-size q s (H.rotate i))+squares q s P i := by
  have ha := H.ha
  have hp := H.pos
  have hs := H.short
  have hr : q+1 ≤ A*q+s := by nlinarith
  have h₀ := Nat.sub_add_cancel hr
  have h₁ := Nat.sub_add_cancel (show q ≤ A*q+s by omega)
  have h₂ : 2*q+1-(q+1)=q := by omega
  have h₃ := congrArg (fun z => q*z) (show 2*q+A-(q+1)+1=q+A by omega)
  unfold squares
  by_cases hi : i.val < s
  · have hm : size q s (H.rotate i) = q+1 := by
      unfold size
      rw [H.step,ite_eq_left hi]
      split <;> omega
    rw [hm,h₂]
    by_cases h : i.val < A-s
    · rw [show size q s i=q from ite_eq_left h]
      nlinarith only [h₀,h₃,D.middle i h]
    have hj : 2*(A-s) ≤ (H.rotate i).val := by
      rw [H.step,ite_eq_left hi]
      omega
    obtain ⟨he,hc⟩ := D.high i (by omega) hi
    rw [show size q s i=q+1 from ite_eq_right h,he,D.top _ hj]
    nlinarith only [h₀,h₃,hc]
  have hl : (H.rotate i).val < A-s := by rw [H.step,ite_eq_right hi]; omega
  have hn : ¬ i.val < A-s := by omega
  rw [show size q s (H.rotate i)=q from ite_eq_left hl,
    show size q s i=q+1 from ite_eq_right hn,show 2*q+1-q=q+1 by omega,
    show 2*q+A-q=q+A by omega]
  have he : bill P (H.rotate i)+s ≤ q+A := by have := D.low _ hl; omega
  nlinarith only [h₁,he,Nat.zero_le (sent P i),Nat.zero_le (saved P i)]

include D in
theorem rows (i : Fin A) :
    size q s i ≤ 2*q+1 ∧ size q s i + size q s (H.rotate.symm i) ≤ 2*q+A ∧
    received P i ≤ 2*q+1-size q s i ∧
    A*q+s-size q s i + size q s (H.rotate.symm i)^2 + bill P i ≤
      (2*q+1-size q s i)*(2*q+A-size q s i) + squares q s P (H.rotate.symm i) := by
  have := small q s i
  have := small q s (H.rotate.symm i)
  have := H.ha
  refine ⟨by omega,by omega,D.width i,?_⟩
  simpa only [Equiv.apply_symm_apply] using D.room (H.rotate.symm i)

end Fits

end RankCompetition.TR05.Jet.Cluster.MidOdd
