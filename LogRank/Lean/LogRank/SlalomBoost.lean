module

public import LogRank.SlalomAmplify

/-! Asymmetric charge after raising one prescribed direction to a power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

variable {v : V → H → ℝ} {w : V → L → ℝ}

/-- The allowed norm grows with the left tensor power. No ambient dimension occurs. -/
theorem no_tests_power (hV : V.Nonempty) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hp : width d (E*(k+1)) ^ depth d F ≤ t)
    (hl : listRank v ≤ b^E)
    (hr : listRank w ≤ b^F)
    {B : V → Matrix H L ℝ} {c : V → Z → ℝ}
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (ha : ∀ i, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i x, test (B i) x ≤ (3*(k:ℝ)+4) * (x ⬝ᵥ x))
    (hc : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i, flat (B i) = Qᵀ *ᵥ c i)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * Real.exp (-(t:ℝ)^(2*d+3)) * V.card) : False := by
  have hvr : listRank (fun i => mono (v i) (k+1)) ≤ b^(E*(k+1)) := by
    rw [pow_mul]
    exact (rank_words v _).trans (Nat.pow_le_pow_left hl _)
  refine no_tests hV (lift_short hQ k) h ht hp hvr (Or.inl hr)
    (fun i => (en_mono _ _).trans (by rw [show en (v i) = 1 from hv i, one_pow]))
    hw (B := fun i => amplify (B i) (v i) k) (c := fun i => pair (mono (v i) k) (c i))
    ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (amplify_action (hv i) (B i) k).trans (ha i)
  · exact fun i => amplify_short (hv i) (hw i) (ha i) (hb i)
  · intro i
    change en (pair _ _) ≤ _
    rw [en_pair,en_mono,show en (v i) = 1 from hv i,one_pow,one_mul]
    exact hc i
  · exact fun i => amplify_lift (hf i) (v i) k
  intro j
  have hc' (i : V) := lift_test (v := v i) (hv i) Q k (w j)
  simp_rw [hc']
  exact htail j

end LogRank.Slalom
