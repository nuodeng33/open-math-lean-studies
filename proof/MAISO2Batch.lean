module

public import MAISO2AvgDiff

@[expose] public section

/-! Effective batch size, bounded response comparison for compactly
supported continuous targets evaluated at any empirical location
perturbed by at most two index steps. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


structure Batch where
  n : ℕ
  b : ℝ
  hb : b ∈ Ioc (0:ℝ) 1

def Batch.size (v : Batch) := v.n+2
def Batch.eff (v : Batch) := (v.size:ℝ)*v.b^2
def Batch.step (v : Batch) := 2/((v.size:ℝ)*v.b)
def Batch.loc (v : Batch) (k : ℕ) := (2*k-(v.size:ℝ))/((v.size:ℝ)*v.b)

def bulk : Filter Batch := Filter.comap Batch.eff atTop

theorem high (t : ℝ) : ∀ᶠ v in bulk, t ≤ v.eff := by
  exact tendsto_comap (eventually_ge_atTop _)

theorem Batch.positive (v : Batch) : 0 < (v.size:ℝ) := by unfold size; positivity

theorem Batch.stride (v : Batch) : 0 < v.step :=
  div_pos zero_lt_two (mul_pos v.positive v.hb.1)

theorem Batch.energy (v : Batch) : 0 < v.eff :=
  mul_pos v.positive (sq_pos_of_pos v.hb.1)

theorem Batch.next (v : Batch) (k : ℕ) : v.loc (k+1) = v.loc k+v.step := by
  unfold loc step
  push_cast
  ring

theorem Batch.perturb (v : Batch) (m k : ℕ) (hm : m ≤ v.size) (hm' : v.size ≤ m+2)
    (z w : ℝ) (hz : |z| ≤ 1) (hw : |w-v.loc k| ≤ 2*v.step) :
    (w-z)^2 ≤ (32+2*((k:ℝ)-m*coinAt v.b z)^2)*v.step^2 := by
  have hb := v.hb.1
  have hn := v.positive
  have he : v.loc k-z = ((k:ℝ)-v.size*coinAt v.b z)*v.step := by
    unfold loc step coinAt
    field_simp;ring
  have hm1 : (m:ℝ) ≤ v.size := by exact_mod_cast hm
  have hm2 : (v.size:ℝ) ≤ m+2 := by exact_mod_cast hm'
  have hp := coin_mem v.hb hz
  have hh : |w-z-((k:ℝ)-m*coinAt v.b z)*v.step| ≤ 4*v.step := by
    have h1 : ((v.size:ℝ)-m)*coinAt v.b z ≤ 2 :=
      (mul_le_of_le_one_right (sub_nonneg.mpr hm1) hp.2).trans (by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr hm1) hp.1
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,he,v.stride,
      mul_le_mul_of_nonneg_right h1 v.stride.le,mul_nonneg h2 v.stride.le]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h3
  linarith only [h3,sq_nonneg (w-z-2*((k:ℝ)-m*coinAt v.b z)*v.step)]

theorem uniform_quad {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u v, |f u-f v| ≤ ε+K*(u-v)^2 := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  simp only [Real.norm_eq_abs] at hM
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hc) ε he
  refine ⟨2*M/d^2,by positivity,?_⟩
  intro u v
  by_cases huv : dist u v < d
  · have h1 := h huv
    rw [Real.dist_eq] at h1
    exact h1.le.trans (le_add_of_nonneg_right (by positivity))
  · rw [Real.dist_eq] at huv
    have hk := pow_le_pow_left₀ hd.le (le_of_not_gt huv) 2
    rw [sq_abs] at hk
    have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*M/d^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    linarith [abs_sub (f u) (f v),hM u,hM v]

#print axioms Batch.perturb
#print axioms uniform_quad

theorem Batch.variance (v : Batch) (m : ℕ) (hm : m ≤ v.size) :
    (32+2*m)*v.step^2 ≤ 136/v.eff := by
  have hb := v.hb.1
  have hn := v.positive
  have hm' : (m:ℝ) ≤ v.size := by exact_mod_cast hm
  have hl : (1:ℝ) ≤ v.size := by exact_mod_cast (show 1 ≤ v.size by unfold size;omega)
  unfold step eff
  field_simp
  linarith

def stencil (v : Batch) (f : ℝ → ℝ) (m : ℕ) (g : ℕ → ℝ) : Prop :=
  m ≤ v.size ∧ v.size ≤ m+2 ∧ ∀ k, ∃ w, |w-v.loc k| ≤ 2*v.step ∧ g k = f w

theorem uniform_avg {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ v in bulk, ∀ z, |z| ≤ 1 → ∀ m g, stencil v f m g →
      |avgCount (coinAt v.b z) m g - f z| ≤ ε := by
  obtain ⟨K,hK,hh⟩ := uniform_quad hc hs (half_pos he)
  filter_upwards [high (272*K/ε)] with v hv z hz m g hg
  obtain ⟨hu,hl,hg⟩ := hg
  have hh' (k : ℕ) : |g k - f z| ≤ ε/2+K*32*v.step^2+
      (K*2*v.step^2)*((k:ℝ)-m*coinAt v.b z)^2 := by
    obtain ⟨w,hw,hw'⟩ := hg k
    rw [hw']
    apply le_trans (hh w z)
    linarith only [mul_le_mul_of_nonneg_left (v.perturb m k hu hl z w hz hw) hK]
  apply le_trans (avg_compare (coin_mem v.hb hz) (by positivity) hh')
  have h1 : 136*K/v.eff ≤ ε/2 := by
    apply (div_le_iff₀ v.energy).mpr
    linarith only [(div_le_iff₀ he).mp hv]
  rw [mul_comm 136 K,mul_div_assoc] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (v.variance m hu) hK]

#print axioms uniform_avg

end
end MAIS.O2.Scalar
