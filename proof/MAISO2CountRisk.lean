module

public import MAISO2MiddleFit

@[expose] public section

/-! Conversion from a bulk interpolation theorem to an ordinary
sample-count budget and a valid absolute-loss estimator. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


theorem cap_of_bulk {P : Batch → Prop} (h : ∀ᶠ v in bulk, P v) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∃ v : Batch, v.b = b ∧ v.eff ≤ C ∧ P v := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 (eventually_comap.mp h)
  let s := max 1 t
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨s+3,by positivity,?_⟩
  intro b hb
  let v : Batch := ⟨⌈s/b^2⌉₊,b,hb⟩
  have hb' := sq_pos_of_pos hb.1
  have h1 : s ≤ (v.n:ℝ)*b^2 := (div_le_iff₀ hb').mp (Nat.le_ceil _)
  have h2 : (v.n:ℝ) < s/b^2+1 := Nat.ceil_lt_add_one (by positivity)
  have h3 := mul_lt_mul_of_pos_right h2 hb'
  rw [add_mul,div_mul_cancel₀ _ hb'.ne'] at h3
  have h4 : v.eff = ((v.n:ℝ)+2)*b^2 := by unfold Batch.eff Batch.size; push_cast;rfl
  have hl : t ≤ v.eff := by rw [h4];linarith [show t ≤ s from le_max_right _ _]
  refine ⟨v,rfl,?_,ht _ hl v rfl⟩
  rw [h4]
  nlinarith [hb.1,hb.2]

def countReport (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) (k : ℕ) : Report ScalarRows :=
  ((),fun _ => θ (f k) (abs_le.mp (hf k)))

theorem count_loss {f : ℕ → ℝ} {p r : ℝ} {n : ℕ} {u : Theta} (hf : ∀ k, |f k| ≤ 1)
    (ha : ∀ k, |f k-a| ≤ r/2) (hp : p ∈ Icc (0:ℝ) 1)
    (hx : |coord u - avgCount p n f| ≤ r) :
    avgCount p n (fun k => cost () u (countReport f hf k)) ≤ r/2 := by
  have he (k : ℕ) : cost () u (countReport f hf k) = |coord u - f k|/2 := by
    simp [cost,countReport,dist_coord,coord_θ]
  rcases le_total (a+r/2) (coord u) with h|h
  · have hh : (fun k => cost () u (countReport f hf k)) =
        fun k => (-1/2)*f k+coord u/2 := by
      funext k
      rw [he,abs_of_nonneg (by linarith [(abs_le.mp (ha k)).2] : 0 ≤ coord u-f k)]
      ring
    rw [hh,avg_linear];linarith only [(abs_le.mp hx).2]
  rcases le_total (coord u) (a-r/2) with hl|hl
  · have hh : (fun k => cost () u (countReport f hf k)) =
        fun k => (1/2)*f k+(-coord u/2) := by
      funext k
      rw [he,abs_of_nonpos (by linarith [(abs_le.mp (ha k)).1] : coord u-f k ≤ 0)]
      ring
    rw [hh,avg_linear];linarith only [(abs_le.mp hx).1]
  apply avg_bound hp
  intro k _
  rw [he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [abs_le];constructor <;>linarith [(abs_le.mp (ha k)).1,(abs_le.mp (ha k)).2]

#print axioms cap_of_bulk
#print axioms count_loss

end
end MAIS.O2.Scalar
