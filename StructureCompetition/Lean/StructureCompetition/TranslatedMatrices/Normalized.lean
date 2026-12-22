module

public import StructureCompetition.TranslatedMatrices.Stretch

/-! Normalized row values converge to evaluation at the leading degrees. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n}

def normalized (t : ℝ) (i : Index W) (p : Vec n) :=
  (t^i.val.val)⁻¹ * (stretch t p ⬝ᵥ column i)

lemma ratio_power {t : ℝ} (h : 0 < t) {a b : ℕ} (hle : a ≤ b) :
    (t^b)⁻¹*t^a = (t⁻¹)^(b-a) := by
  rw [inv_pow,inv_mul_eq_div,div_eq_iff (by positivity),inv_mul_eq_div,
    eq_div_iff (by positivity),← pow_add,Nat.add_sub_of_le hle]

lemma normalized_term (i : Index W) (p : Vec n) (j : Fin n) :
    Tendsto (fun t : ℝ => (t^i.val.val)⁻¹ * (t^j.val*p j*column i j)) atTop
      (𝓝 (if j = i.val then p j else 0)) := by
  rcases lt_trichotomy j i.val with hj|rfl|hj
  · simp only [hj.ne,↓reduceIte]
    have hn := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (i.val.val-j.val)
    rw [zero_pow (Nat.sub_pos_of_lt hj).ne'] at hn
    have h := (hn.mul_const (p j)).mul_const (column i j)
    rw [zero_mul,zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← ratio_power ht (show j.val ≤ i.val.val from hj.le)]
    ring
  · simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [(column_leads i).1,mul_one,inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]
  simp only [hj.ne',↓reduceIte]
  simp only [(column_leads i).2 j hj,mul_zero]
  exact tendsto_const_nhds

theorem normalized_limit (i : Index W) (p : Vec n) :
    Tendsto (fun t => normalized t i p) atTop (𝓝 (p i.val)) := by
  have hh := tendsto_finsetSum (f := fun (j : Fin n) (t : ℝ) => (t^i.val.val)⁻¹ * (t^j.val*p j*column i j))
    (a := fun j => if j = i.val then p j else 0) Finset.univ (fun j _ => normalized_term i p j)
  simpa [normalized,dotProduct,stretch_apply,Finset.mul_sum] using hh

end

end StructureCompetition.TranslatedMatrices
