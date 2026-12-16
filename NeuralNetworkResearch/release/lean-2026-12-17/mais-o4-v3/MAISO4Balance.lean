import MAISO4Core

/-! # A stationary small-bias branch by a sign argument
Only existence is used. The scale limit does not require uniqueness or a regular
choice of roots. The scalar normalization follows the balanced-pair calculation. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def cx (q x : ℝ) := q*(x/2+1/3)+q^2*(x^4/24-x^3/6+x^2/4-x/6-5/24)
def hx (q x : ℝ) := x^2+q*(x^3/3-x^2+x+1/3)+q^2*(-x^4/12+x^2/2-2*x/3-1/4)
def dc (q x : ℝ) := q/2+q^2*(x^3/6-x^2/2+x/2-1/6)
def dh (q x : ℝ) := 2*x+q*(x^2-2*x+1)+q^2*(-x^3/3+x-2/3)
def stat (q x : ℝ) := 2*dc q x*hx q x-dh q x*cx q x

def edge (q : ℝ) := (1-q)*(q^14+q^13-q^12-6*q^11-15*q^10+15*q^9+37*q^8-
    44*q^7-43*q^6+33*q^5+27*q^4-18*q^3+q^2+67*q-43)/72

theorem signs (q : ℝ) :
    stat q 0 = q^3*(5-4*q)/72 ∧ stat q (q^2) = q^3*edge q := by
  unfold stat dc hx dh cx edge
  constructor <;> ring

theorem root_exists : ∀ᶠ q in 𝓝[>] (0:ℝ), ∃ x : ℝ, 0 < x ∧ x < q^2 ∧ stat q x = 0 := by
  have he : Continuous edge := by unfold edge; fun_prop
  have hh := he.continuousAt.eventually (gt_mem_nhds (show edge 0 < 0 by norm_num [edge]))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with q hq h1 h2
  change 0 < q at hq
  change edge q < 0 at h1
  change q < 1 at h2
  have hp : 0 < stat q 0 := by
    rw [(signs q).1]
    have : 0 < 5-4*q := by linarith
    positivity
  have hn : stat q (q^2) < 0 := by
    rw [(signs q).2]
    exact mul_neg_of_pos_of_neg (by positivity) h1
  have hc : Continuous (stat q) := by unfold stat cx hx dc dh; fun_prop
  obtain ⟨x,⟨hl,hr⟩,h⟩ := intermediate_value_Icc' (show 0 ≤ q^2 by positivity)
    hc.continuousOn (show 0 ∈ Icc (stat q (q^2)) (stat q 0) from ⟨hn.le,hp.le⟩)
  exact ⟨x,hl.lt_of_ne (by rintro rfl; linarith),hr.lt_of_ne (by rintro rfl; linarith),h⟩

def root (q : ℝ) := if h : ∃ x : ℝ, 0 < x ∧ x < q^2 ∧ stat q x = 0 then
    Classical.choose h else 0

theorem root_spec : ∀ᶠ q in 𝓝[>] (0:ℝ),
    0 < root q ∧ root q < q^2 ∧ stat q (root q) = 0 := by
  filter_upwards [root_exists] with q h
  rw [root,dif_pos h]
  exact Classical.choose_spec h

abbrev small := 𝓝[>] (0:ℝ)
theorem tend_q : Tendsto (fun q : ℝ => q) small (𝓝 0) := nhdsWithin_le_nhds

theorem root_limit : Tendsto root small (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using tend_q.pow 2)
  · filter_upwards [root_spec] with q h using h.1.le
  · filter_upwards [root_spec] with q h using h.2.1.le

theorem root_rate : Tendsto (fun q => root q / q) small (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tend_q
  · filter_upwards [root_spec,self_mem_nhdsWithin] with q h hq using div_nonneg h.1.le
      (show 0 < q from hq).le
  · filter_upwards [root_spec,self_mem_nhdsWithin] with q h hq
    exact (div_le_iff₀ (show 0 < q from hq)).mpr (by simpa [sq] using h.2.1.le)

theorem cx_limit : Tendsto (fun q => cx q (root q)/q) small (𝓝 (1/3)) := by
  let f : ℝ × ℝ → ℝ := fun p => p.2/2+1/3+
    p.1*(p.2^4/24-p.2^3/6+p.2^2/4-p.2/6-5/24)
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.tendsto _).comp (tend_q.prodMk_nhds root_limit)
  rw [show f (0,0) = 1/3 by norm_num [f]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  change 0 < q at hq
  simp only [f,cx,Function.comp_apply]
  field_simp

theorem hx_limit : Tendsto (fun q => hx q (root q)/q) small (𝓝 (1/3)) := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2*p.2.1+p.2.1^3/3-p.2.1^2+p.2.1+1/3+
    p.1*(-p.2.1^4/12+p.2.1^2/2-2*p.2.1/3-1/4)
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.tendsto _).comp (tend_q.prodMk_nhds (root_limit.prodMk_nhds root_rate))
  rw [show f (0,0,0) = 1/3 by norm_num [f]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  change 0 < q at hq
  simp only [f,hx,Function.comp_apply]
  field_simp
  ring

def A (q : ℝ) := cx q (root q)/hx q (root q)
def B (q : ℝ) := A q * root q

theorem A_limit : Tendsto A small (𝓝 1) := by
  have ht := cx_limit.div hx_limit (by norm_num)
  rw [div_self (show (1:ℝ)/3 ≠ 0 by norm_num)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact div_div_div_cancel_right₀ (show 0 < q from hq).ne' _ _

theorem B_limit : Tendsto B small (𝓝 0) := by
  simpa only [mul_zero] using A_limit.mul root_limit

theorem B_rate : Tendsto (fun q => B q/q) small (𝓝 0) := by
  simpa only [B,mul_zero,mul_div_assoc] using A_limit.mul root_rate

theorem branch : ∀ᶠ q in small, 0 < q ∧ q < 1 ∧ 0 < A q ∧ 0 < B q ∧ B q < A q ∧
    A q * hx q (root q) = cx q (root q) ∧ A q*dh q (root q)=2*dc q (root q) := by
  filter_upwards [root_spec,self_mem_nhdsWithin,A_limit.eventually (lt_mem_nhds zero_lt_one),
    tend_q.eventually (gt_mem_nhds zero_lt_one),root_limit.eventually (gt_mem_nhds zero_lt_one),
    hx_limit.eventually (lt_mem_nhds (show 0 < (1:ℝ)/3 by norm_num))] with q hr hq ha hu hl hh
  change 0 < q at hq
  change 0 < A q at ha
  change root q < 1 at hl
  change 0 < hx q (root q)/q at hh
  have hp : hx q (root q) ≠ 0 := by intro he; rw [he,zero_div] at hh; exact lt_irrefl _ hh
  have he : A q * hx q (root q) = cx q (root q) := div_mul_cancel₀ _ hp
  refine ⟨hq,hu,ha,mul_pos ha hr.1,mul_lt_of_lt_one_right ha hl,he,?_⟩
  apply mul_right_cancel₀ hp
  rw [mul_right_comm,he]
  have ht := hr.2.2
  unfold stat at ht
  linarith only [ht]

#print axioms branch
#print axioms A_limit
#print axioms B_rate

end
end MAIS.O4.Endpoint
