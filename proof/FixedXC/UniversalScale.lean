module

public import FixedXC.Scale

/-! One set of weights works for every combination of two rows in different bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {t : ℕ} {K : ℝ}

/-- At each fixed coordinate pair, either widen every right endpoint or
widen every left endpoint by its own multiplicative span. -/
def Buffered (K : ℝ) (L R : Fin t → ℝ) : Prop :=
  (∀ i j, i < j → K*K*(R i * R i / L i) ≤ L j) ∨
  (∀ i j, i < j → K*K*R i ≤ L j * L j / R j)

/-- The first alternative uses the right endpoint as representative, the
second uses the left endpoint. Either choice permits any two interior rows. -/
theorem universal_staircase {X : Type} (hK : 1 < K) (L R : Fin t → ℝ)
    (T : Fin t → X → ℝ) (hL : ∀ i, 0 < L i) (hR : ∀ i, L i ≤ R i)
    (hl : ∀ i x, L i ≤ T i x) (hu : ∀ i x, T i x ≤ R i) (hg : Buffered K L R) :
    ∃ a : Fin t → X → ℝ, (∀ i x, 0 < a i x) ∧ ∀ i j, i < j → ∀ x y,
      K * (T j y / L j) * a i x ≤ a j y ∧ K * (R i / T j y) * a j y ≤ a i x := by
  have kp := zero_lt_one.trans hK
  have rp (i) := (hL i).trans_le (hR i)
  have tp (i x) := (hL i).trans_le (hl i x)
  rcases hg with up | down
  · have hr (i) : R i ≤ R i * R i / L i :=
      (le_div_iff₀ (hL i)).mpr (mul_le_mul_of_nonneg_left (hR i) (rp i).le)
    obtain ⟨v, hv, step⟩ := staircase hK L R (fun i => R i * R i / L i) hL hR hr up
    refine ⟨fun i x => v i * T i x / R i, fun i x => div_pos (mul_pos (hv i) (tp i x))
      (rp i), fun i j hij x y => ?_⟩
    obtain ⟨lo, hi⟩ := step i j hij
    have hip := rp i
    have hjp := rp j
    have hil := hL i
    have hjl := hL j
    have hty := tp j y
    constructor
    · calc
        _ ≤ K * (T j y / L j) * v i := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos kp (div_pos hty hjl)).le
          exact (div_le_iff₀ hip).mpr (mul_le_mul_of_nonneg_left (hu i x) (hv i).le)
        _ = (K * (R j / L j) * v i) * T j y / R j := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lo hty.le) hjp.le
    · calc
        _ = (K * (R i * R i / L i / R j) * v j) * L i / R i := by field_simp
        _ ≤ v i * L i / R i :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hil.le) hip.le
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hl i x) (hv i).le) hip.le
  · have hsmall (i) : L i * L i / R i ≤ L i :=
      (div_le_iff₀ (rp i)).mpr (mul_le_mul_of_nonneg_left (hR i) (hL i).le)
    have hsmallp (i) := div_pos (mul_pos (hL i) (hL i)) (rp i)
    obtain ⟨v,hv,step⟩ := staircase hK (fun i => L i * L i / R i) L R
      hsmallp hsmall hR down
    refine ⟨fun i _ => v i, fun i _ => hv i, fun i j hij x y => ?_⟩
    obtain ⟨lo,hi⟩ := step i j hij
    have hjp := rp j
    have hjl := hL j
    constructor
    · calc
        _ ≤ K * (R j / L j) * v i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hu j y) hjl.le) kp.le) (hv i).le
        _ = K * (L j / (L j * L j / R j)) * v i := by field_simp
        _ ≤ _ := lo
    · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (rp i).le hjl (hl j y)) kp.le) (hv j).le) hi

end FixedXC.Power
