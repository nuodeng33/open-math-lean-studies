module

public import LogRank.MixingProtocol

/-! A trace-norm expansion characterization of the log-rank conjecture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


def NoExpansion :=
  ∃ A p : ℕ, 32 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (f : Fin (2^screen (A*height r^p)) → Fin (2^screen (A*height r^p)) → Bool),
    (bitMatrix f).rank ≤ r →
    ¬ (Mixes (A*height r^p) f ∧ Mixes (A*height r^p) (Function.swap f))

theorem no_expansion_of_claim (h : Claim) : NoExpansion := by
  obtain ⟨A,p,hd⟩ := claim_iff_polyCost.mp h
  refine ⟨A+32,p+1,by omega,by omega,?_⟩
  intro r f hr he
  have hp : 0 < height r := height_pos _
  have hx : height r ≤ height r ^ (p+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ p+1)
  have hc : A*height (bitMatrix f).rank^p + 2 ≤ (A+32)*height r^(p+1) := by
    conv_rhs => rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (height_mono hr) p).trans
        (Nat.pow_le_pow_right hp (Nat.le_succ _))))
      (le_trans (by decide : 2 ≤ 32) (Nat.le_mul_of_pos_right _ (hp.trans_le hx)))
  have hu : 32 ≤ (A+32)*height r^(p+1) :=
    le_trans (by omega : 32 ≤ A+32) (Nat.le_mul_of_pos_right _ (hp.trans_le hx))
  exact no_mix_of_short (by omega : 2 < (A+32)*height r^(p+1))
    ((height_mono hr).trans (hx.trans (Nat.le_mul_of_pos_left _ (by omega)))) hc
    (hd _ _ _) he.1

theorem claim_of_no_expansion (h : NoExpansion) : Claim := by
  obtain ⟨A,p,ha,hp,he⟩ := h
  by_contra hn
  obtain ⟨r,f,hr,hf,hg⟩ := no_claim hn ha hp
  have hu : 0 < A*height r^p := Nat.mul_pos (by omega) (pow_pos (height_pos _) _)
  exact he r f hr ⟨mixes_of_failure hu hf,mixes_of_failure hu hg⟩

theorem claim_iff_no_expansion : Claim ↔ NoExpansion :=
  ⟨no_expansion_of_claim,claim_of_no_expansion⟩

end LogRank.Angle
