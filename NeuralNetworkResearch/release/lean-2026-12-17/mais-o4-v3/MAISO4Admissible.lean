import MAISO4ScaledRows
/-! # A fixed-density smooth chart with a uniform normal quadratic remainder -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

structure Admissible (q K : ℝ) : Prop extends Regular q K where
  al : 3/4 < A q
  ar : A q < 5/4
  br : B q < 1/2
  sl : slope q < 0

theorem admissible : ∃ K, ∀ᶠ q in small, Admissible q K := by
  obtain ⟨K,hK⟩ := regular
  refine ⟨K,?_⟩
  filter_upwards [hK,A_limit.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)),
    A_limit.eventually (gt_mem_nhds (show (1:ℝ) < 5/4 by norm_num)),
    B_limit.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    slope_limit.eventually (gt_mem_nhds (show (-1:ℝ)/6 < 0 by norm_num))]
      with q h ha hb hc hd
  exact ⟨h,ha,hb,hc,by simpa using (div_lt_iff₀ (sq_pos_of_pos h.hq)).mp hd⟩

variable {q K : ℝ} {ι : Type*} {f : Filter ι}
theorem Admissible.neighborhood (h : Admissible q K)
    {a g b t : ι → ℝ} (ha : Tendsto a f (𝓝 (A q))) (hg : Tendsto g f (𝓝 (-A q)))
    (hb : Tendsto b f (𝓝 (B q))) (ht : Tendsto t f (𝓝 0)) :
    ∀ᶠ i in f, Smooth (a i) (g i) (b i) (t i) := by
  have ht' : Tendsto (fun i => |t i|) f (𝓝 0) := by simpa using ht.abs
  filter_upwards [
    ha.eventually (lt_mem_nhds (show 1/2 < A q by linarith [h.al])),
    ha.eventually (gt_mem_nhds (show A q < 2 by linarith [h.ar])),
    hg.eventually (lt_mem_nhds (show -2 < -A q by linarith [h.ar])),
    hg.eventually (gt_mem_nhds (show -A q < -1/2 by linarith [h.al])),
    hb.eventually (gt_mem_nhds (show B q < 1 by linarith [h.br])),
    ht'.eventually_lt hb h.bias, ((hg.add hb).add ht').eventually
      (gt_mem_nhds (show -A q+B q+0 < 0 by linarith [h.interior])),
    ht'.eventually_lt ((ha.add hg).add hb) (show 0 < A q+-A q+B q by linarith [h.bias])]
    with i a₁ a₂ g₁ g₂ b₂ d e j
  exact ⟨⟨⟨a₁.le,g₁.le,by linarith [abs_nonneg (t i)]⟩,a₂.le,g₂.le,b₂.le⟩,d,e,j⟩

def pad (q K : ℝ) := q*(1-q)*(B q)^3/(A q)^2 + q^2*K

theorem Admissible.core_up (h : Admissible q K) {g : ℝ} (he : Shell (A q) g (B q)) :
    core q (A q) g (B q) ≤ ref q + slope q*(g+A q) + pad q K*(g+A q)^2 := by
  have ha := h.pos
  have hg : g ≤ (-1:ℝ)/2 := he.2.2.1
  have hgn : g < 0 := by linarith
  have hv := (abs_le.mp (h.hK _ _ _ _ _ _ h.root he)).2
  simp only [Deviation,sub_self,sub_neg_eq_add,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add,
    mul_zero] at hv
  have hid : u0 g (B q) - u0 (-A q) (B q)-B q^3/(3*(-A q)^2)*(g+A q) =
      -(B q^3*(g+A q)^2/(A q)^2)/(3*g) := by
    unfold u0
    field_simp [hgn.ne]
    ring
  have hx : 0 ≤ B q^3*(g+A q)^2/(A q)^2 := by have := h.bias; positivity
  have hy := (div_le_iff_of_neg (show 3*g < 0 by linarith)).mpr
      (show (B q^3*(g+A q)^2/(A q)^2)*(3*g) ≤ -(B q^3*(g+A q)^2/(A q)^2)
        by nlinarith only [hx,mul_le_mul_of_nonneg_left hg hx])
  rw [← hid] at hy
  unfold core ref slope pad dg
  unfold core
  have hh := mul_nonneg h.hq.le (show 0 ≤ 1-q by linarith [h.hu])
  simp only [div_eq_mul_inv] at hy ⊢
  linarith only [mul_le_mul_of_nonneg_left hy hh,mul_le_mul_of_nonneg_left hv (sq_nonneg q)]

#print axioms admissible
#print axioms Admissible.core_up

end
end MAIS.O4.Endpoint
