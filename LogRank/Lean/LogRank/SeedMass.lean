module

public import LogRank.DeficitSubset

/-! A single diagonal multiplier recovers the witness on its support.
It need not be Boolean, positive or bounded away from zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset Matrix ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {b : Bool}
    {K l B : ℕ} {e : ℝ} {S : Space X}

theorem masked_rank {u : X → ℝ} (hu : u ∈ S) :
    (witness f b K e (supp u) l).rank ≤ dim ((1 ⊔ columns f)^l * S) := by
  let U := (1 ⊔ columns f)^l * S
  let A := supp u
  let w (x : ↥A) := (u x.val)⁻¹
  let L := (LinearMap.mulLeft ℝ w).comp (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥A → X))
  rw [← finrank_span_range_col]
  apply le_trans _ (Submodule.finrank_map_le L U)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  let z := gap f b K e (agree f b y.val)
  refine ⟨_,Submodule.mul_mem_mul
    ((1 ⊔ columns f).pow_mem_pow (gap_mem f b K e (agree f b y.val)) l) hu,?_⟩
  funext x
  change (u x.val)⁻¹ * ((z x.val)^l * u x.val) = (z x.val)^l
  rw [mul_comm _ (u x.val),inv_mul_cancel_left₀ ((mem_supp u _).mp x.property)]

theorem Calibrated.mass [Nonempty X] [Nonempty Y] (h : Calibrated f b (256*B) (l*2) e)
    (hb : 0 < B) (hl : 0 < l) {u : X → ℝ} (hu : u ∈ S) :
    (supp u).card*(2*B)^(l*2) ≤ dim ((1 ⊔ columns f)^l * S) * Fintype.card X := by
  by_cases ha : (supp u).Nonempty
  · have hh := h.subrank (by omega) hl ha
    have hm := (masked_rank (f := f) (b := b) (K := 256*B) (e := e) (l := l) hu)
    have hz := hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
    rw [show ((256*B:ℕ):ℝ)/4 = 2*B*32 by push_cast; ring,mul_pow (2*(B:ℝ)) 32,
      ← mul_assoc,← mul_assoc] at hz
    exact_mod_cast le_of_mul_le_mul_right hz (by positivity)
  simp [not_nonempty_iff_eq_empty.mp ha]

end LogRank.Correlation
