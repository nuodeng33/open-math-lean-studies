module

public import SignBudget.Balance

@[expose] public section

/-!
# The leading constant of a continuous positive algebraic branch

An elementary argument suffices for the first term. If the normalized
branch did not tend to a positive limit, every value strictly between its
lower and upper limits would be a root of the same nonzero polynomial.
-/

set_option autoImplicit false
open Polynomial Filter Topology Set Finset
open scoped Polynomial
noncomputable section
namespace SignBudget.Growth

def weight (q : ℝ) (i : Pair) := i.2 + q * i.1

def initial (S : Terms) (a : Pair → ℝ) (q b : ℝ) : Poly :=
  ∑ i ∈ S.filter (fun i => weight q i = b), monomial i.1 (a i)

variable {S : Terms} {a : Pair → ℝ} {q b : ℝ}

theorem initial_ne {i : Pair} (hi : i ∈ S) (hz : a i ≠ 0) :
    initial S a q (weight q i) ≠ 0 := by
  have h : (initial S a q (weight q i)).coeff i.1 = a i := by
    rw [initial,finsetSum_coeff,sum_eq_single_of_mem i
      (show i ∈ S.filter (fun j => weight q j = weight q i) from mem_filter.mpr ⟨hi,rfl⟩),
      coeff_monomial_same]
    intro j hj hn
    rw [coeff_monomial]
    apply Finsupp.single_eq_of_ne
    intro he
    have hl := (mem_filter.mp hj).2
    unfold weight at hl
    rw [he] at hl
    exact hn (Prod.ext he.symm (by exact_mod_cast (add_right_cancel hl)))
  intro he
  rw [he,coeff_zero] at h
  exact hz h.symm

def scaled (a : Pair → ℝ) (q b x t : ℝ) (i : Pair) :=
  (a i * x^i.1) * Real.exp ((b-weight q i)*t)

theorem scaled_eq (a : Pair → ℝ) (q b y t : ℝ) (i : Pair) :
    scaled a q b (y * Real.exp (q*t)) t i =
      value a y t i * Real.exp (b*t) := by
  unfold scaled value weight
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    show (b-((i.2:ℝ)+q*i.1))*t = (i.2:ℝ)*(-t) + b*t - i.1*(q*t) by ring,
    Real.exp_sub,Real.exp_add]
  field_simp

theorem scaled_limit (a : Pair → ℝ) (x : ℝ) (h : ∀ i ∈ S, b ≤ weight q i) :
    Tendsto (fun t : ℝ => ∑ i ∈ S, scaled a q b x t i) atTop
      (𝓝 ((initial S a q b).eval x)) := by
  rw [initial, eval_finsetSum, sum_filter]
  apply tendsto_finsetSum
  intro i hi
  rw [eval_monomial]
  rcases (h i hi).eq_or_lt with he|hl
  · simp [scaled,he]
  · rw [ite_eq_right hl.ne']
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg (sub_neg.mpr hl))
    simpa only [scaled,mul_zero,Function.comp_def,id] using (hh.const_mul (a i * x^i.1))

theorem between {v : ℝ → ℝ} (hc : ContinuousOn v (Ioi 0))
    (hU : IsBoundedUnder (· ≤ ·) atTop v) (hL : IsBoundedUnder (· ≥ ·) atTop v)
    {x : ℝ} (hx : x ∈ Ioo (liminf v atTop) (limsup v atTop)) :
    ∃ᶠ t in atTop, v t = x := by
  apply frequently_atTop.mpr
  intro t
  obtain ⟨y,hy,hy'⟩ := frequently_atTop.mp
    (frequently_lt_of_liminf_lt hU.isCoboundedUnder_ge hx.1) (max t 1)
  obtain ⟨z,hz,hz'⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup hL.isCoboundedUnder_le hx.2) y
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hz
    (hc.mono (show Icc y z ⊆ Ioi 0 from fun _ ha =>
      lt_of_lt_of_le zero_lt_one (((le_max_right t 1).trans hy).trans ha.1)))
    (show x ∈ Icc (v y) (v z) from ⟨hy'.le,hz'.le⟩)
  exact ⟨w,((le_max_left _ _).trans hy).trans hw.1,he⟩

theorem branch_limit (hn : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    {u : ℝ → ℝ} (hp : ∀ t > (0:ℝ), 0 < u t) (hc : ContinuousOn u (Ioi 0))
    (he : ∀ t > (0:ℝ), ∑ i ∈ S, value a (u t) t i = 0) :
    ∃ (q : ℚ) (c : ℝ), 0 < c ∧
      Tendsto (fun t => u t * Real.exp ((q:ℝ)*t)) atTop (𝓝 c) := by
  obtain ⟨q,hq⟩ := bounded_log hn ha hp hc he
  let v := fun t => u t * Real.exp ((q:ℝ)*t)
  let B := bound S a
  have hv : ContinuousOn v (Ioi 0) :=
    hc.mul (Real.continuous_exp.continuousOn.comp
      (continuousOn_const.mul continuousOn_id) (mapsTo_univ _ _))
  have hb : ∀ᶠ t in atTop, Real.exp (-B) ≤ v t ∧ v t ≤ Real.exp B := by
    filter_upwards [hq,eventually_gt_atTop (0:ℝ)] with t ht ht'
    have h : Real.exp (Real.log (u t) + (q:ℝ)*t) = v t := by
      rw [Real.exp_add,Real.exp_log (hp _ ht')]
    rw [← h,Real.exp_le_exp,Real.exp_le_exp]
    exact abs_le.mp ht
  have hL := isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
  have hU := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)
  refine ⟨q,liminf v atTop,lt_of_lt_of_le (Real.exp_pos _)
    (le_liminf_of_le hU.isCoboundedUnder_ge (hb.mono fun _ h => h.1)),
    tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hU hL⟩
  by_contra! h
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (weight (q:ℝ)) hn
  apply (Ioo_infinite h)
  refine (finite_setOfPred_isRoot (initial_ne (q := (q:ℝ)) hi (ha _ hi))).subset ?_
  intro x hx
  have heq := between hv hU hL hx
  change (initial S a (q:ℝ) (weight q i)).eval x = 0
  by_contra hne
  have hlim := (scaled_limit a x hmin).eventually_ne hne
  apply heq
  filter_upwards [hlim,eventually_gt_atTop (0:ℝ)] with t ht ht' het
  apply ht
  rw [← het]
  unfold v
  simp only [scaled_eq, ← Finset.sum_mul, he t ht',zero_mul]

theorem first_term {n : ℕ} {P : ℕ → Poly} (hn : ∃ j ≤ n, P j ≠ 0)
    {u : ℝ → ℝ} (hp : ∀ t > (0:ℝ), 0 < u t) (hc : ContinuousOn u (Ioi 0))
    (he : ∀ t > (0:ℝ), ∑ j ∈ range (n+1), (P j).eval (Real.exp (-t)) * u t ^ j = 0) :
    ∃ (q : ℚ) (c : ℝ), 0 < c ∧
      Tendsto (fun t => u t * Real.exp ((q:ℝ)*t)) atTop (𝓝 c) := by
  obtain ⟨S,a,hS,ha,h⟩ := expand hn
  exact branch_limit hS ha hp hc (fun t ht => (h (u t) t).trans (he t ht))

end SignBudget.Growth
