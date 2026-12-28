module

public import SignBudget.Squeeze
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-!
# The endpoint rate and its transfer to any fixed gap

No compactness of the parameter space, fixed program, or bound on the
coefficients of the gate operands is used. A hypothesis gives each
individual endpoint exponent. All the transfer statements below follow
from it and the unrestricted multiplication model.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Rate

variable {s t δ : ℝ} {m n : ℕ}

theorem gapAt_mono : Monotone gapAt := by
  intro a b h
  unfold gapAt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_le_exp.mpr h]

private theorem two_product_gain (hd : 0 < δ) (hs : δ ≤ s) (hu : s < 1) :
    E 2 s ≤ (1-s)/(1+s) * (1-δ/2) := by
  let q : Poly := C (1/2) * (X * (C 3 - X * X))
  have hq : Feasible 2 q := by
    have h := Built.start.gate Built.start.x_mem Built.start.x_mem
    have h' := h.gate h.x_mem (Submodule.sub_mem _ (h.const_mem 3) (made _ _ _))
    exact ⟨_,h',scale (1/2) (made _ _ _)⟩
  obtain ⟨S,hS,hq'⟩ := hq
  -- Rescale by the improved lower endpoint, then weaken the factor.
  let b := 1 - (1-s)*(1-δ/2)
  have hsb : s ≤ b := by unfold b; nlinarith
  have hb : b < 1 := by
    have : 0 < 1-δ/2 := by linarith
    exact sub_lt_self _ (mul_pos (by linarith) this)
  have hpos : 0 < b := (hd.trans_le hs).trans_le hsb
  have hmov : Moves q s b := by
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    have h₁ : (1-x)*(1-δ/2) ≤ (1-s)*(1-δ/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h₂ : (1-x)^2 * (2+x) ≤ 2 * ((1-x)*(1-δ/2)) := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1-x)*(2+x) ≤ 2*(1-δ/2) by nlinarith) (show 0 ≤ 1-x by linarith)]
    have h₃ : 0 ≤ (1-x)^2 * (2+x) := mul_nonneg (sq_nonneg _) (by linarith)
    simp only [q,eval_mul,eval_C,eval_X,eval_sub,mem_Icc,b]
    constructor <;> constructor <;> linarith
  have hcomp : E 2 s ≤ E 0 b := by
    apply le_E
    intro P hP ε he
    exact E_le ((show Feasible 2 q from ⟨_,hS,hq'⟩).comp hP) (he.after hmov)
  apply (hcomp.trans (linear_upper 0 hpos hb)).trans
  have hsp := hd.trans_le hs
  rw [div_mul_eq_mul_div]
  conv_rhs => rw [show (1-s)*(1-δ/2) = 1-b by unfold b; ring]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)

theorem squeeze_two (ht : 0 < t) (hst : t ≤ s) :
    s + (-Real.log (1-gapAt t/2)) ≤ squeeze 2 s := by
  have h := two_product_gain (gapAt_pos ht) (gapAt_mono hst) (gapAt_lt_one s)
  have hpos : 0 < 1-gapAt t/2 := by linarith [gapAt_lt_one t]
  rw [gapAt_ratio] at h
  have h' := Real.log_le_log (squeeze_E_pos 2 (ht.trans_le hst)) h
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne',Real.log_exp] at h'
  unfold squeeze
  linarith

/-- Any prescribed initial precision is reached with finite budget. -/
theorem squeeze_unbounded (ht : 0 < t) : Tendsto (fun m => squeeze m t) atTop atTop := by
  let b := -Real.log (1-gapAt t/2)
  have hb : 0 < b := neg_pos.mpr
    (Real.log_neg (by linarith [gapAt_lt_one t]) (by linarith [gapAt_pos ht]))
  have hi (k : ℕ) : t + (k:ℝ)*b ≤ squeeze (2*k) t := by
    induction k with
    | zero => simpa using (squeeze_bounds 0 ht).1
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_succ]
      apply le_trans _ (squeeze_comp (2*k) 2 ht)
      apply le_trans _ (squeeze_two ht (squeeze_bounds (2*k) ht).1)
      change t + ((k:ℝ)+1)*b ≤ squeeze (2*k) t + b
      linarith
  refine tendsto_atTop.mpr fun a => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt ((a-t)/b)
  rw [div_lt_iff₀ hb] at hk
  filter_upwards [eventually_ge_atTop (2*k)] with m hm
  apply le_trans _ (squeeze_mono_budget hm ht)
  exact (show a ≤ t + (k:ℝ)*b by linarith).trans (hi k)

def endpointRate (α : ℕ → ℝ) : ℝ :=
  sSup ((fun n : ℕ => (α n)^((n:ℝ)⁻¹)) '' Ici 1)

variable (α : ℕ → ℝ) (ha : ∀ m, Tendsto (fun t : ℝ => squeeze m t / t) atTop (𝓝 (α m)))
include ha

private theorem alpha_pos (m : ℕ) : 0 < α m :=
  zero_lt_one.trans_le (alpha_bounds α ha m).1

private theorem root_bdd :
    BddAbove ((fun n : ℕ => (α n)^((n:ℝ)⁻¹)) '' Ici 1) := by
  refine ⟨2,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  have hn' : n ≠ 0 := (show 0 < n from hn).ne'
  have h := Real.rpow_le_rpow (alpha_pos α ha n).le (alpha_bounds α ha n).2
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 2) hn'] at h

theorem root_le_endpointRate (hn : 0 < n) :
    α n ^ ((n:ℝ)⁻¹) ≤ endpointRate α :=
  le_csSup (root_bdd α ha) ⟨n,hn,rfl⟩

theorem endpointRate_bounds : 1 ≤ endpointRate α ∧ endpointRate α ≤ 2 := by
  constructor
  · have h := root_le_endpointRate α ha (n := 1) (by decide)
    exact (alpha_bounds α ha 1).1.trans (show α 1 ≤ endpointRate α by simpa using h)
  · unfold endpointRate
    refine csSup_le (image_nonempty.mpr nonempty_Ici) ?_
    rintro _ ⟨n,hn,rfl⟩
    have hn' : n ≠ 0 := (show 0 < n from hn).ne'
    have h := Real.rpow_le_rpow (alpha_pos α ha n).le (alpha_bounds α ha n).2
      (show 0 ≤ (n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 2) hn'] at h

omit ha in
private theorem below_root {x : ℝ} (hx : x < endpointRate α) :
    ∃ n : ℕ, 0 < n ∧ x < α n ^ ((n:ℝ)⁻¹) := by
  unfold endpointRate at hx
  obtain ⟨_,⟨n,hn,rfl⟩,he⟩ := exists_lt_of_lt_csSup (image_nonempty.mpr nonempty_Ici) hx
  exact ⟨n,hn,he⟩

/-- Fekete's argument applied to the reciprocal endpoint orders. -/
theorem endpointRate_tendsto :
    Tendsto (fun m : ℕ => α m ^ ((m:ℝ)⁻¹)) atTop (𝓝 (endpointRate α)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : 0 < x
    · obtain ⟨n,hn,hx'⟩ := below_root α hx
      have hsub : Submultiplicative (fun i => (α i)⁻¹) := by
        intro i j
        rw [←mul_inv]
        exact (inv_le_inv₀ (alpha_pos α ha _) (mul_pos (alpha_pos α ha _) (alpha_pos α ha _))).mpr
          (alpha_supermul α ha _ _)
      have hx'' : (α n)⁻¹ ^ ((n:ℝ)⁻¹) < x⁻¹ := by
        rw [Real.inv_rpow (alpha_pos α ha _).le]
        exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (alpha_pos α ha _) _) h).mpr hx'
      filter_upwards [hsub.eventually_rpow_lt_of_rpow_lt
        (fun i => (inv_pos.mpr (alpha_pos α ha i)).le) hn.ne' hx''] with m hm
      rw [Real.inv_rpow (alpha_pos α ha _).le] at hm
      exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (alpha_pos α ha _) _) h).mp hm
    · exact Eventually.of_forall fun m =>
        (le_of_not_gt h).trans_lt (Real.rpow_pos_of_pos (alpha_pos α ha m) _)
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (root_le_endpointRate α ha hm).trans_lt hx



omit ha in
theorem squeeze_mono (m : ℕ) (ht : 0 < t) (hst : t ≤ s) :
    squeeze m t ≤ squeeze m s := by
  apply neg_le_neg
  apply Real.log_le_log (squeeze_E_pos m (ht.trans_le hst))
  apply le_E
  intro p hp ε he
  exact E_le hp ⟨he.1,fun x hx => he.2 x ⟨(gapAt_mono hst).trans hx.1,hx.2⟩⟩

/-- Any base strictly below the endpoint rate transfers with one
constant to every budget and every logarithmic gap above a threshold. -/
theorem uniform_geometric (ht : 0 < t) {c : ℝ} (hc : 0 < c) (h : c < endpointRate α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (s : ℝ), t ≤ s → C*c^m*s ≤ squeeze m s := by
  obtain ⟨n,hn,he⟩ := below_root α h
  have hp : c^n < α n := by
    rw [← Real.pow_rpow_inv_natCast hc.le hn.ne'] at he
    exact (Real.rpow_lt_rpow_iff (by positivity) (alpha_pos α ha _).le
      (by positivity : 0 < (n:ℝ)⁻¹)).mp he
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((ha n).eventually_const_lt hp)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((squeeze_unbounded ht).eventually (eventually_ge_atTop T))
  let C := ((max 1 c)^(M+n))⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro m s hs
  have hs' := ht.trans_le hs
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsmall : m ≤ M+n
    · have he' : C * c^m ≤ 1 := by
        unfold C
        rw [← div_eq_inv_mul, div_le_one (by positivity)]
        exact (pow_le_pow_left₀ hc.le (le_max_right 1 c) m).trans
          (pow_le_pow_right₀ (le_max_left _ _) hsmall)
      exact (mul_le_of_le_one_left hs'.le he').trans (squeeze_bounds m hs').1
    · have hn' : m-n+n = m := by omega
      have hstep : c^n * squeeze (m-n) s ≤ squeeze n (squeeze (m-n) s) := by
        have hT' := (hM (m-n) (by omega)).trans (squeeze_mono (m-n) ht hs)
        exact ((lt_div_iff₀ (squeeze_pos (m-n) hs')).mp (hT _ hT')).le
      have hi : C * c^(m-n) * s ≤ squeeze (m-n) s := ih (m-n) (by omega)
      calc
        C * c^m * s = c^n * (C * c^(m-n) * s) := by rw [show c^m = c^(m-n)*c^n from by rw [←pow_add,hn']]; ring
        _ ≤ c^n * squeeze (m-n) s := mul_le_mul_of_nonneg_left hi (pow_nonneg hc.le n)
        _ ≤ squeeze n (squeeze (m-n) s) := hstep
        _ ≤ squeeze (m-n+n) s := squeeze_comp (m-n) n hs'
        _ = squeeze m s := congrArg (fun i => squeeze i s) hn'

/-- Minimum logarithmic amplification over a full half-line of gaps. -/
def amplification (m : ℕ) (t : ℝ) : ℝ :=
  sInf ((fun s : ℝ => squeeze m s / s) '' Ici t)

omit ha in
theorem amplification_ge {a : ℝ} (h : ∀ s, t ≤ s → a ≤ squeeze m s / s) :
    a ≤ amplification m t := by
  unfold amplification
  refine le_csInf (image_nonempty.mpr nonempty_Ici) ?_
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

omit ha in
theorem amplification_one (m : ℕ) (ht : 0 < t) : 1 ≤ amplification m t := by
  apply amplification_ge
  intro s hs
  exact (one_le_div (ht.trans_le hs)).mpr (squeeze_bounds m (ht.trans_le hs)).1

omit ha in
theorem amplification_le (m : ℕ) (ht : 0 < t) (hs : t ≤ s) :
    amplification m t ≤ squeeze m s /s := by
  unfold amplification
  refine csInf_le ?_ ⟨s,hs,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (one_le_div (ht.trans_le hx)).mpr (squeeze_bounds m (ht.trans_le hx)).1

theorem amplification_le_alpha (m : ℕ) (ht : 0 < t) :
    amplification m t ≤ α m := by
  apply ge_of_tendsto (ha m)
  filter_upwards [eventually_ge_atTop t] with s hs
  exact amplification_le m ht hs

omit ha in
private theorem root_geom {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (C*c^m)^((m:ℝ)⁻¹)) atTop (𝓝 c) := by
  have hl : Tendsto (fun m : ℕ => C^((m:ℝ)⁻¹)*c) atTop (𝓝 c) := by
    have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Real.rpow_zero,one_mul] using
      ((tendsto_const_nhds (x := C)).rpow ht (Or.inl hC.ne')).mul_const c
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [Real.mul_rpow hC.le (by positivity),Real.pow_rpow_inv_natCast hc.le hm.ne']

/-- The endpoint rate is exactly the asymptotic guaranteed amplification,
with the adverse gap chosen separately at each budget. -/
theorem amplification_tendsto (ht : 0 < t) :
    Tendsto (fun m : ℕ => (amplification m t)^((m:ℝ)⁻¹)) atTop (𝓝 (endpointRate α)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hp : 0 < endpointRate α := zero_lt_one.trans_le (endpointRate_bounds α ha).1
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hx hp)
    obtain ⟨hxc,hc⟩ := max_lt_iff.mp hc
    obtain ⟨C,hC,hb⟩ := uniform_geometric α ha ht hc hc'
    filter_upwards [(root_geom hC hc).eventually_const_lt hxc] with m hm
    apply hm.trans_le
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact amplification_ge fun s hs => (le_div_iff₀ (ht.trans_le hs)).mpr (hb m _ hs)
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    refine lt_of_le_of_lt ?_ hx
    exact (Real.rpow_le_rpow (zero_le_one.trans (amplification_one m ht))
      (amplification_le_alpha α ha m ht) (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans
      (root_le_endpointRate α ha hm)


def pointRate (t : ℝ) (m : ℕ) := squeeze m t ^ ((m:ℝ)⁻¹)

omit ha in
theorem pointRate_pos (ht : 0 < t) (m : ℕ) : 0 < pointRate t m :=
  Real.rpow_pos_of_pos (squeeze_pos m ht) _

omit ha in
theorem pointRate_above (ht : 0 < t) : IsBoundedUnder (· ≤ ·) atTop (pointRate t) := by
  have h := root_geom ht (show (0:ℝ) < 2 by norm_num)
  apply h.isBoundedUnder_le.mono_le
  exact Eventually.of_forall fun m => Real.rpow_le_rpow (squeeze_pos m ht).le
    ((squeeze_bounds m ht).2.trans_eq (mul_comm _ _)) (by positivity)

omit ha in
theorem pointRate_below (ht : 0 < t) : IsBoundedUnder (· ≥ ·) atTop (pointRate t) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun m => (pointRate_pos ht m).le)

omit ha in
theorem pointRate_limsup (ht : 0 < t) : limsup (pointRate t) atTop ≤ 2 := by
  have h := root_geom ht (show (0:ℝ) < 2 by norm_num)
  refine le_trans ?_ h.limsup_eq.le
  refine limsup_le_limsup ?_ (pointRate_below ht).isCoboundedUnder_le h.isBoundedUnder_le
  exact Eventually.of_forall fun m => Real.rpow_le_rpow (squeeze_pos m ht).le
    ((squeeze_bounds m ht).2.trans_eq (mul_comm _ _)) (by positivity)

theorem endpointRate_le_liminf (ht : 0 < t) :
    endpointRate α ≤ liminf (pointRate t) atTop := by
  have ht' : Tendsto (fun m : ℕ => t^((m:ℝ)⁻¹)) atTop (𝓝 1) := by
    have hg : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := t)).rpow hg (Or.inl ht.ne')
  have h := (amplification_tendsto α ha ht).mul ht'
  rw [mul_one] at h
  refine le_trans h.liminf_eq.ge ?_
  refine liminf_le_liminf ?_ h.isBoundedUnder_ge (pointRate_above ht).isCoboundedUnder_ge
  refine Eventually.of_forall fun m => ?_
  have hA := zero_le_one.trans (amplification_one m ht)
  dsimp only [pointRate]
  rw [←Real.mul_rpow hA ht.le]
  exact Real.rpow_le_rpow (mul_nonneg hA ht.le)
    ((le_div_iff₀ ht).mp (amplification_le m ht le_rfl)) (by positivity)

/-- Lower and upper accumulation rates for the unrestricted sign error. -/
theorem fixed_gap (hd : 0 < δ) (h1 : δ < 1) :
    let R := fun m : ℕ => (-Real.log (E m δ)) ^ ((m:ℝ)⁻¹)
    endpointRate α ≤ liminf R atTop ∧ liminf R atTop ≤ limsup R atTop ∧
      limsup R atTop ≤ 2 := by
  let t := Real.log ((1+δ)/(1-δ))
  have ht : 0 < t := Real.log_pos ((one_lt_div (sub_pos.mpr h1)).mpr (by linarith))
  have hh : (fun m : ℕ => (-Real.log (E m δ)) ^ ((m:ℝ)⁻¹)) = pointRate t := by
    funext m
    dsimp only [pointRate,squeeze,t]
    rw [gapAt_of_gap hd h1]
  dsimp only
  rw [hh]
  exact ⟨endpointRate_le_liminf α ha ht,
    liminf_le_limsup (pointRate_above ht) (pointRate_below ht), pointRate_limsup ht⟩

end SignBudget.Rate
