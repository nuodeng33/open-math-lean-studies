module

public import LogRank.GlideAim

/-! Read the original right dictionary before amplifying the prescribed direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Matrix Jet Moment Compression Slalom
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

variable {v : V → H → ℝ} {w : V → L → ℝ}

/-- The cost may use the mass of the original test. The tensor extension is free. -/
theorem no_tests_flex (hV : V.Nonempty) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hp : width d (E*(k+1)) ^ depth d F ≤ t)
    (hl : listRank v ≤ b^E)
    (hr : listRank w ≤ b^F ∨ 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^F)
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
  let D := Slalom.lift Q k
  have hs := room_of_powers h ht hp
  have hw' : Priced w (MatchScale.length d) b F := by
    rcases hr with hr|hr
    · exact Priced.rank hr _
    have ht₀ := hs.pos
    refine Priced.model (M := rightShape Q) (x := fun i => pair (v i) (c i))
      (by positivity : 0 < ((t^d:ℕ):ℝ)^2) ?_ ?_ ?_ (MatchScale.long d)
    · intro i
      rw [rightShape_read (hf i), ha]
    · intro i
      rw [en_pair, show en (v i) = 1 from hv i, one_mul]
      exact hc i
    rwa [rightShape_mass]
  have hv' (i : V) : en (mono (v i) (k+1)) = 1 :=
    (en_mono _ _).trans (by rw [show en (v i) = 1 from hv i, one_pow])
  let C : Lens.Left.Witness D d t V :=
    ⟨fun i => mono (v i) (k+1), w, fun i => amplify (B i) (v i) k,
      fun i => pair (mono (v i) k) (c i), hv', hw,
      fun i => (amplify_action (hv i) (B i) k).trans (ha i),
      fun i => amplify_short (hv i) (hw i) (ha i) (hb i),
      fun i => (en_pair _ _).trans_le (by
        rw [en_mono,show en (v i) = 1 from hv i,one_pow,one_mul]
        exact hc i),
      fun i => amplify_lift (hf i) (v i) k,
      Lens.split_tail hv' (by
        intro j
        have htest (i : V) := lift_test (v := v i) (hv i) Q k (w j)
        unfold D
        simp_rw [htest]
        exact htail j)⟩
  exact impossible_priced C hV (lift_short hQ k) hs (Priced.rank hvr _) hw'
    (width_le d _) (le_refl (depth d _))

end LogRank.GlideAim
