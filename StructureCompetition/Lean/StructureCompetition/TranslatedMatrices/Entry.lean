module

public import StructureCompetition.TranslatedMatrices.Highest

/-! Rescaling detects a nonzero coefficient on the last antidiagonal. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A : Mat n} {W : Space n} {i j : Fin n} {p q : ℝ → Vec n}

def entry (A : Mat n) (W : Space n) (p q : ℝ → Vec n) (h : ℕ) (a b : Fin n)
    (t : ℝ) := (t^h)⁻¹ * (stretch t (p t) a * stretch t (q t) b * block A W a b)

lemma entry_low {a b : Fin n} {h : ℕ} (hl : a.val + b.val ≤ h) {t : ℝ} (ht : 0 < t) :
    entry A W p q h a b t =
      (t⁻¹)^(h - (a.val+b.val)) * (p t a * q t b * block A W a b) := by
  rw [entry,stretch_apply,stretch_apply,← ratio_power ht hl,pow_add]
  ring

lemma entry_limit {a b : Fin n} {h : ℕ} {u v : Vec n}
    (hp : Tendsto p atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 v))
    (hm : h < a.val+b.val → block A W a b = 0) :
    Tendsto (entry A W p q h a b) atTop
      (𝓝 (if a.val+b.val = h then u a * v b * block A W a b else 0)) := by
  rcases le_or_gt (a.val+b.val) h with hle|hle
  · have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (h-(a.val+b.val))
    have hz := ht.mul (((tendsto_pi_nhds.mp hp a).mul
      (tendsto_pi_nhds.mp hq b)).mul_const (block A W a b))
    have he : (0:ℝ)^(h-(a.val+b.val)) * (u a*v b*block A W a b) =
        (if a.val+b.val = h then u a * v b * block A W a b else 0) := by
      rcases hle.eq_or_lt with e|e
      · simp [e]
      simp [e.ne,zero_pow (Nat.sub_pos_of_lt e).ne']
    rw [← he]
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (entry_low hle ht).symm
  unfold entry
  simp only [hm hle,mul_zero,ite_self]
  exact tendsto_const_nhds

end

end StructureCompetition.TranslatedMatrices
