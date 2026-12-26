module

public import RankCompetition.NR01.TransferWave
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! One smooth branch for each closed source interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter Set
open scoped ContDiff Topology

namespace RankCompetition.NR01.Transfer

def hinge (x : ℝ) := (max x 0)^2

lemma hinge_deriv (x : ℝ) : HasDerivAt hinge (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [hinge,max_eq_right hy.le]
  · have ht : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] 0) (𝓝 (max (0:ℝ) 0)) :=
      (continuous_id.max continuous_const).continuousWithinAt
    simp only [max_self, mul_zero] at ht ⊢
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ne : y ≠ 0 := hy
    rw [slope_def_field]
    rcases le_total y 0 with h | h
    · simp [hinge,max_eq_right h]
    · simp [hinge,max_eq_left h,sq,ne]
  · rw [max_eq_left hx.le]
    apply (show HasDerivAt (fun y : ℝ => y^2) (2*x) x by
      simpa using (hasDerivAt_id' x).fun_pow 2).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [hinge,max_eq_left hy.le]

lemma hinge_once : ContDiff ℝ 1 hinge := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hinge_deriv x).differentiableAt, ?_⟩
  simp_rw [show deriv hinge = fun x => 2*max x 0 from funext fun x => (hinge_deriv x).deriv]
  fun_prop

def delta (c x : ℝ) := max (x - right c) 0 - max (left c - x) 0

lemma delta_left {c x : ℝ} (h : x ≤ left c) : delta c x = x-left c := by
  unfold delta
  rw [max_eq_right (sub_nonpos.mpr (h.trans (left_lt_right _).le)),
      max_eq_left (sub_nonneg.mpr h)]
  ring

lemma delta_right {c x : ℝ} (h : right c ≤ x) : delta c x = x-right c := by
  unfold delta
  rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr ((left_lt_right _).le.trans h))]
  ring

lemma delta_mid {c x : ℝ} (hl : left c ≤ x) (hr : x ≤ right c) : delta c x = 0 := by
  simp [delta,max_eq_right (sub_nonpos.mpr hr),max_eq_right (sub_nonpos.mpr hl)]

lemma delta_near (c x : ℝ) : |(x - delta c x) - c| ≤ 1/2 := by
  rw [abs_le]
  rcases le_total x (left c) with hl | hl
  · rw [delta_left hl]
    unfold left
    constructor <;> linarith
  rcases le_total (right c) x with hr | hr
  · rw [delta_right hr]
    unfold right
    constructor <;> linarith
  rw [delta_mid hl hr]
  unfold left at hl
  unfold right at hr
  constructor <;> linarith

lemma delta_sq (c x : ℝ) :
    (delta c x)^2 = hinge (x-right c) + hinge (left c-x) := by
  unfold delta hinge
  rcases le_total x (right c) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr ((left_lt_right _).le.trans h))]
    ring

lemma delta_deriv (c x : ℝ) :
    HasDerivAt (fun y => (delta c y)^2) (2*delta c x) x := by
  simp_rw [delta_sq]
  have h := ((hinge_deriv _).comp x ((hasDerivAt_id' x).sub_const (right c))).add
    ((hinge_deriv _).comp x ((hasDerivAt_id' x).const_sub (left c)))
  convert h using 1
  · rfl
  unfold delta
  ring

lemma delta_once (c : ℝ) : ContDiff ℝ 1 (fun x => (delta c x)^2) := by
  simp_rw [delta_sq]
  exact (hinge_once.comp (contDiff_id.sub contDiff_const)).add
    (hinge_once.comp (contDiff_const.sub contDiff_id))

def qx (m : Field) (z : Pt) := Dx m z / m z
def qt (m : Field) (z : Pt) := Dt m z / m z - 1

structure Gauge (m : Field) (z : Pt) : Prop where
  pos : 0 < m z
  reg : Once m z
  disk : (qx m z)^2 + (qt m z)^2 ≤ 1

variable {z : Pt} {a : ℝ} {m : Field}

lemma Gauge.jet (h : Gauge m z) :
    Jet m z (m z * qx m z) (m z * (qt m z + 1)) := by
  have hm := h.pos
  apply (selfJet h.reg.diff).adjust <;> simp only [qx,qt, sub_add_cancel] <;> field_simp

def branch (c a : ℝ) (z : Pt) := a * z.2^2 / (z.2^2+(delta c z.1)^2)

lemma branch_pos (c : ℝ) (ha : 0 < a) (ht : 0 < z.2) : 0 < branch c a z := by
  unfold branch
  positivity

lemma branch_gauge (c : ℝ) (ha : 0 < a) (ht : 0 < z.2) : Gauge (branch c a) z := by
  refine ⟨branch_pos _ ha ht, ?_, ?_⟩
  · have h : Once (fun p => (delta c p.1)^2) z :=
      (delta_once c).contDiffAt.comp z contDiffAt_fst
    exact (contDiffAt_const.mul (contDiffAt_snd.pow 2)).div
      ((contDiffAt_snd.pow 2).add h) (by dsimp; positivity)
  · have h := ((Jet.second z).sq.scale a).div
      ((Jet.second z).sq.add ((Jet.first z).comp (delta_deriv c _)))
      (by dsimp; positivity)
    unfold qx qt branch
    rw [h.dx, h.dt]
    apply le_of_eq
    field_simp
    ring

lemma branch_product {c d b : ℝ}
    (ht : 0 < z.2)
    (hp : a*b ≤ (max 0 (|c-d|-1))^2) :
    branch c a z * branch d b z ≤ z.2^2 := by
  have hgap : max 0 (|c-d|-1) ≤ |delta c z.1 - delta d z.1| := by
    apply max_le (abs_nonneg _)
    have h₁ := abs_le.mp (delta_near c z.1)
    have h₂ := abs_le.mp (delta_near d z.1)
    rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith [le_abs_self (delta c z.1 - delta d z.1),
      neg_le_abs (delta c z.1 - delta d z.1)]
  have hgp := hp.trans (pow_le_pow_left₀ (le_max_left _ _) hgap 2)
  rw [sq_abs] at hgp
  unfold branch
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right hgp (show 0 ≤ z.2^4 by positivity)
  linarith only [h, mul_nonneg (sq_nonneg z.2) (sq_nonneg (z.2^2+delta c z.1*delta d z.1))]

end RankCompetition.NR01.Transfer
