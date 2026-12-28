module

public import LogRank.MatchError

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

/-! A single amplified test for a fixed contraction.

The matrix is independent of the tested unit vectors and the synthesis vector.
The zero-fold tensor is included. -/

variable {H L J : Type} {g p : ℕ} {I : Finset (Fin g)}

def active (p : ℕ) : Finset (Fin (256*p)) :=
  (univ : Finset (Fin (2*p))).map (Fin.castLEEmb (by omega))

@[simp] theorem active_card (p : ℕ) : (active p).card = 2*p := by
  simp [active]

def amplifier (Q : Matrix J (H × L) ℝ) (p : ℕ) :
    Matrix (Output H L J (256*p)) (Words H L (256*p)) ℝ :=
  detector Q (active p) p

variable [Fintype H] [Fintype L] [Fintype J]
  {Q : Matrix J (H × L) ℝ} {v : H → ℝ} {w : L → ℝ}
  {B : Matrix H L ℝ} {c : J → ℝ} {S : ℝ}

theorem detector_complete (hQ : Contract Q)
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hB : Contract Bᵀ) (hl : B *ᵥ w = v) (hr : Bᵀ *ᵥ v = w)
    (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b)) (hS : 1 ≤ S) (hc : c ⬝ᵥ c ≤ S)
    (hm : I.card = 2*p) (hg : 73*I.card ≤ g) :
    ∃ k : Output H L J g → ℝ,
      mass k ≤ (2*S)^I.card ∧
      mass ((detector Q I p)ᵀ *ᵥ k - pure v w g) ≤ (1/4:ℝ)^I.card * Real.exp S := by
  let E := B - vecMulVec v w
  have h : B = E + vecMulVec v w := (sub_add_cancel _ _).symm
  have he := sub_pair_left hv hr
  have hf := sub_pair_right hw hl
  have ht := contract_sub_pair hw hl hB
  have hs : mMass E ≤ S := by
    unfold E
    rw [mMass_sub hv hw hl, mMass_eq hq]
    exact (sub_le_self _ zero_le_one).trans ((contract_transpose hQ c).trans hc)
  refine ⟨witness c v w E I p, mass_witness_le hv hw hS hc hs I p, ?_⟩
  rw [mass_diff hq h]
  refine (remainder_mass_le hv hw h he hf ht hs (b := 72) (by norm_num) hg p).trans_eq ?_
  simpa only [Nat.cast_ofNat] using quarter_price hm S

theorem amplifier_complete (hQ : Contract Q)
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hB : Contract Bᵀ) (hl : B *ᵥ w = v) (hr : Bᵀ *ᵥ v = w)
    (hq : ∀ a b, B a b = (Qᵀ *ᵥ c) (a,b)) (hS : 1 ≤ S) (hc : c ⬝ᵥ c ≤ S)
    (p : ℕ) :
    ∃ k : Output H L J (256*p) → ℝ,
      k ⬝ᵥ k ≤ (2*S)^(2*p) ∧
      mass ((amplifier Q p)ᵀ *ᵥ k - pure v w (256*p)) ≤
        (1/4:ℝ)^(2*p) * Real.exp S := by
  have hg : 73*(active p).card ≤ 256*p := by rw [active_card]; omega
  simpa only [active_card, amplifier, mass] using
    detector_complete hQ hv hw hB hl hr hq hS hc (active_card p) hg

theorem amplifier_sound (hQ : Contract Q)
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (p : ℕ) :
    mass (amplifier Q p *ᵥ pure v w (256*p)) ≤ 2^(2*p) * mass (Q *ᵥ pair v w) ^ p := by
  simpa only [active_card, amplifier] using detector_pure_le hQ hv hw (active p) p

end LogRank.Match
