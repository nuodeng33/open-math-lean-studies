module

public import SignBudget.Composition
public import Mathlib.Topology.Algebra.Polynomial
public import SignBudget.DegreeBound

@[expose] public section

/-!
# Composition in the logarithmic gap coordinate

The rescaled output intervals have gap (1-E)/(1+E). Even when E is
not attained, any fixed outer program can be used with arbitrarily
small extra tolerance, by continuity at the inner interval endpoints.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Rate

def gapAt (t : ℝ) := (Real.exp t - 1) / (Real.exp t + 1)
def squeeze (m : ℕ) (t : ℝ) := -Real.log (E m (gapAt t))

variable {t δ ε : ℝ} {m n : ℕ}

theorem gapAt_pos (ht : 0 < t) : 0 < gapAt t :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) (by positivity)

theorem gapAt_lt_one (t : ℝ) : gapAt t < 1 :=
  (div_lt_one (by positivity : 0 < Real.exp t + 1)).mpr (by linarith)

theorem gapAt_ratio (t : ℝ) :
    (1 - gapAt t) / (1 + gapAt t) = Real.exp (-t) := by
  rw [gapAt,Real.exp_neg]
  have h := Real.exp_pos t
  field_simp
  ring

theorem gapAt_neg_log (h : 0 < ε) :
    gapAt (-Real.log ε) = (1-ε)/(1+ε) := by
  rw [gapAt,Real.exp_neg,Real.exp_log h]
  field_simp

theorem gapAt_of_gap (hd : 0 < δ) (h1 : δ < 1) :
    gapAt (Real.log ((1+δ)/(1-δ))) = δ := by
  have h := sub_pos.mpr h1
  rw [gapAt,Real.exp_log (by positivity)]
  field_simp
  ring

theorem linear_upper (m : ℕ) (hd : 0 < δ) (h1 : δ < 1) :
    E m δ ≤ (1-δ)/(1+δ) := by
  have h : 0 < 1+δ := by positivity
  have hp : Feasible 0 (C (2/(1+δ))*X) :=
    ⟨_, Built.start, scale _ Built.start.x_mem⟩
  apply E_le (hp.mono (Nat.zero_le _))
  refine ⟨div_nonneg (by linarith) h.le, ?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  simp only [eval_mul,eval_C,eval_X,abs_le]
  constructor <;> constructor <;> field_simp <;> linarith

theorem squeeze_error (m : ℕ) (ht : 0 < t) :
    Real.exp (-t) ^ (2^m : ℕ) ≤ E m (gapAt t) ∧ E m (gapAt t) ≤ Real.exp (-t) := by
  rw [←gapAt_ratio]
  have hd := gapAt_pos ht
  have h1 := gapAt_lt_one t
  refine ⟨?_, linear_upper m hd h1⟩
  rw [gapAt_ratio]
  by_cases h : m = 0
  · subst m
    rw [←gapAt_ratio]
    exact degree_lower 0 hd h1
  · have hlow := degree_lower_pos (Nat.pos_of_ne_zero h) hd h1
    rw [gapAt_ratio] at hlow
    exact (pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) (Nat.sub_le _ _)).trans hlow

theorem squeeze_E_pos (m : ℕ) (ht : 0 < t) : 0 < E m (gapAt t) :=
  (pow_pos (Real.exp_pos _) _).trans_le (squeeze_error m ht).1

theorem squeeze_bounds (m : ℕ) (ht : 0 < t) :
    t ≤ squeeze m t ∧ squeeze m t ≤ (2:ℝ)^m*t := by
  obtain ⟨hl,hu⟩ := squeeze_error m ht
  have h := Real.log_le_log (squeeze_E_pos m ht) hu
  have h' := Real.log_le_log (pow_pos (Real.exp_pos _) _) hl
  rw [Real.log_pow,Real.log_exp] at h'
  rw [Real.log_exp] at h
  push_cast at h'
  unfold squeeze
  constructor <;> linarith

theorem squeeze_pos (m : ℕ) (ht : 0 < t) : 0 < squeeze m t :=
  ht.trans_le (squeeze_bounds m ht).1

theorem squeeze_tendsto (m : ℕ) : Tendsto (squeeze m) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (squeeze_bounds m ht).1

theorem squeeze_mono_budget (h : m ≤ n) (ht : 0 < t) :
    squeeze m t ≤ squeeze n t := by
  apply neg_le_neg
  apply Real.log_le_log (squeeze_E_pos n ht)
  exact le_E (fun p hp ε he => E_le (hp.mono h) he)

private theorem slack {p : Poly} {η : ℝ} (h : Fits p δ ε) (hδ : δ ≤ 1)
    (hη : ε < η) : ∀ᶠ y in 𝓝 δ, Fits p y η := by
  have hf : Continuous (fun x : ℝ => |p.eval x - 1|) :=
    (p.continuous.sub continuous_const).abs
  have hg : Continuous (fun x : ℝ => |p.eval (-x) + 1|) :=
    ((p.continuous.comp continuous_neg).add continuous_const).abs
  obtain ⟨hf₀,hg₀⟩ := h.2 δ ⟨le_rfl,hδ⟩
  have h₁ := hf.continuousAt.eventually_lt continuousAt_const (hf₀.trans_lt hη)
  have h₂ := hg.continuousAt.eventually_lt continuousAt_const (hg₀.trans_lt hη)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr,?_⟩
  intro y hy
  refine ⟨h.1.trans hη.le,?_⟩
  intro x hx
  by_cases hx' : δ ≤ x
  · obtain ⟨a,b⟩ := h.2 x ⟨hx',hx.2⟩
    exact ⟨a.trans hη.le,b.trans hη.le⟩
  · have hyx := hx.1
    have hx'' : dist x δ < r := by
      rw [Real.dist_eq,abs_lt] at hy ⊢
      constructor <;> linarith
    exact ⟨(hr' hx'').1.le,(hr' hx'').2.le⟩

private theorem rescale_exact {p : Poly} (hp : Feasible m p) (he : Fits p δ ε) :
    ∃ q, Feasible m q ∧ Moves q δ ((1-ε)/(1+ε)) := by
  have h := he.1
  have h' : 0 < 1+ε := by linarith
  obtain ⟨S,hS,hp⟩ := hp
  refine ⟨C ((1+ε)⁻¹)*p,⟨S,hS,scale _ hp⟩,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := he.2 x hx
  rw [abs_le] at a b
  simp only [eval_mul,eval_C]
  constructor <;> constructor <;> field_simp <;> linarith

theorem E_comp (m n : ℕ) (h : 0 < E m δ) :
    E (m+n) δ ≤ E n ((1-E m δ)/(1+E m δ)) := by
  apply le_E
  intro p hp ε he
  apply le_of_forall_gt_imp_ge_of_dense
  intro η hη
  have hδ : (1-E m δ)/(1+E m δ) ≤ 1 :=
    (div_le_one (by positivity : 0 < 1+E m δ)).mpr (by linarith)
  have hc : ContinuousAt (fun x : ℝ => (1-x)/(1+x)) (E m δ) :=
    (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (by change (1:ℝ) + E m δ ≠ 0; positivity)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (slack he hδ hη))
  obtain ⟨b,⟨q,hq,hfit⟩,hb⟩ := exists_lt_of_csInf_lt (errors_nonempty m δ)
    (show E m δ < E m δ + r by linarith)
  have hge := E_le hq hfit
  have hbr : dist b (E m δ) < r := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  obtain ⟨q',hq',hm⟩ := rescale_exact hq hfit
  exact E_le (hq'.comp hp) (Fits.after (hr' hbr) hm)

theorem squeeze_comp (m n : ℕ) (ht : 0 < t) :
    squeeze n (squeeze m t) ≤ squeeze (m+n) t := by
  apply neg_le_neg
  apply Real.log_le_log (squeeze_E_pos (m+n) ht)
  rw [squeeze,gapAt_neg_log (squeeze_E_pos m ht)]
  exact E_comp m n (squeeze_E_pos m ht)

variable (α : ℕ → ℝ) (ha : ∀ m, Tendsto (fun t : ℝ => squeeze m t / t) atTop (𝓝 (α m)))
include ha

theorem alpha_bounds (m : ℕ) : 1 ≤ α m ∧ α m ≤ (2:ℝ)^m := by
  constructor
  · apply ge_of_tendsto (ha m)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (one_le_div ht).mpr (squeeze_bounds m ht).1
  · apply le_of_tendsto (ha m)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (div_le_iff₀ ht).mpr (squeeze_bounds m ht).2

theorem alpha_supermul (m n : ℕ) : α m * α n ≤ α (m+n) := by
  apply le_of_tendsto_of_tendsto ((ha m).mul ((ha n).comp (squeeze_tendsto m))) (ha (m+n))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change squeeze m t / t * (squeeze n (squeeze m t) / squeeze m t) ≤ squeeze (m+n) t / t
  have hs := squeeze_pos m ht
  field_simp
  exact squeeze_comp m n ht

end SignBudget.Rate
