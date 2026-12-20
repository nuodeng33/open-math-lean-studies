module
public import RowTrace
@[expose] public section

/-! A uniform comparison for positive examples and for one particular
negative example. The proof covers L=4 without a separate enumeration. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}

def anchor (i : Datum L) := p i = (L+1)/2 ∧ c i = 1
def good (i : Datum L) := label i = 1 ∨ anchor i
def height (L : ℕ) := (((L+1)/2 : ℕ):ℝ)
def coeff (i : Datum L) := ((p i:ℝ)+c i) / height L

theorem height_range (v : Regime L ε η) : 2 ≤ height L ∧ height L ≤ L ∧ (L:ℝ) ≤ 2*height L := by
  have h := v.four
  unfold height
  exact_mod_cast (show 2 ≤ (L+1)/2 ∧ (L+1)/2 ≤ L ∧ L ≤ 2*((L+1)/2) by omega)

theorem get_anchor (v : Regime L ε η) : ∃ i : Datum L, anchor i ∧ label i = -1 := by
  have h := v.four
  obtain ⟨i,hi,_⟩ := encoding_bijective (L:=L) ((L+1)/2) 1 (by omega) le_rfl
    (by omega) (by omega)
  exact ⟨i,hi,by simp only [label,hi.1,hi.2];split <;> [omega;rfl]⟩

theorem coeff_bounds (v : Regime L ε η) (i : Datum L) :
    1/B L ≤ coeff i ∧ coeff i ≤ 4 := by
  have hh := height_range v
  have hh' : 0 < height L := by linarith
  have h1 : (1:ℝ) ≤ c i := by exact_mod_cast (encoded i).2.1
  have h2 : (p i:ℝ) ≤ L := by exact_mod_cast (encoded i).1
  have h3 : (c i:ℝ) ≤ L := by exact_mod_cast (encoded i).2.2.1
  unfold coeff
  constructor
  · exact (one_div_le_one_div_of_le hh' (by unfold B;linarith : height L ≤ B L)).trans
      (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (p i)]) hh'.le)
  · exact (div_le_iff₀ hh').mpr (by linarith)

theorem geom (v : Regime L ε η) {i : Datum L} (hg : good i) :
    |1-coeff i| *(1+1/(16*B L)) + 5/16*coeff i ≤ c i := by
  have ⟨h1,h2⟩ := coeff_bounds v i
  have hh := (height_range v).1
  have hh' : 0 < height L := by linarith
  have hb := bpos L
  have h3 : (1:ℝ) ≤ c i := by exact_mod_cast (encoded i).2.1
  have hf : 1/(16*B L) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [b_min v])
  have h0 : 0 < coeff i := lt_of_lt_of_le (by positivity) h1
  rcases le_total (coeff i) 1 with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    have hk : 1/(16*B L) ≤ coeff i/16 := by
      rw [show 1/(16*B L) = (1/B L)/16 by ring]
      linarith
    linarith only [h3,h0,hk,mul_nonneg h0.le (show 0 ≤ 1/(16*B L) by positivity)]
  rw [abs_of_nonpos (sub_nonpos.mpr ha)]
  have hx := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ha)
  rcases hg with h | ⟨h,h'⟩
  · have he : (p i:ℝ)+1 ≤ c i := by
      have : p i < c i := by unfold label at h; split at h <;> [assumption;norm_num at h]
      exact_mod_cast this
    have hc : coeff i ≤ c i - 1/2 :=
      (div_le_iff₀ hh').mpr (by linarith only [he,mul_le_mul_of_nonneg_left hh (show 0 ≤ (c i:ℝ)-1/2 by linarith)])
    linarith only [hc,hx,h2]
  · have hp : (p i:ℝ) = height L := by rw [h];rfl
    have hc : (c i:ℝ) = 1 := by exact_mod_cast h'
    have hi : coeff i ≤ 3/2 := (div_le_iff₀ hh').mpr (by linarith only [hp,hc,hh])
    linarith only [hc,hx,hi]

theorem tilt_identity (v : Regime L ε η) (i : Datum L) (u : Hidden) :
    gate u (x i) - coeff i * gate u (probe L) =
      (1 - coeff i)*u.1 + c i*delta u := by
  have hp : 0 < height L := by linarith only [(height_range v).1]
  have hh : coeff i * height L = (p i:ℝ) + c i := div_mul_cancel₀ _ hp.ne'
  change (u.1 + u.2.1 * p i + u.2.2 * c i) -
    coeff i * (u.1 + u.2.1 * height L + u.2.2 * 0) = _
  unfold delta
  linarith only [congrArg (fun t => t*u.2.1) hh]

theorem Hot.compare (u : Hot L s q) (v : Regime L ε η) {i : Datum L} (hg : good i) :
    coeff i * (s*gate q.2 (probe L) + 5/16*T s q) ≤ s*gate q.2 (x i) := by
  have he := tilt_identity v i q.2
  have hh := mul_le_mul_of_nonneg_right (geom v hg) u.pos.le
  have hc := neg_le_abs (s*((1-coeff i)*q.2.1))
  rw [abs_mul,sign_abs u.sign,one_mul,abs_mul] at hc
  have hd : T s q = s * delta q.2 := rfl
  have ht := mul_le_mul_of_nonneg_left u.bias (abs_nonneg (1-coeff i))
  have hk := congrArg (fun t => s*t) he
  rw [mul_add s ((1 - coeff i)*q.2.1),← mul_assoc s (c i:ℝ) (delta q.2),mul_comm s (c i:ℝ),mul_assoc (c i:ℝ),← hd] at hk
  linarith only [hh,hc,ht,hk]

#print axioms Hot.compare

end MAIS.CoinLine.Mixed.Geometry
