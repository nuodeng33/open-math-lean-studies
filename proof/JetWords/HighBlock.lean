module
public import JetWords.LowPlane
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Section 6.7. The coordinates in this file are ordered from
    degree 54 down to degree 6, so their dilation weights are 2 to 50. -/
namespace JetWords.LowPlane
noncomputable section
open Set
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000

abbrev Block := Fin 49 → ℝ
def weight (i : Fin 49) := i.val + 2
def radius : ℝ := 1 / 2^100
def Small (y : Block) (R : ℝ) :=
  ∀ i, |y i| ≤ radius * (R/64)^weight i
def scaled (y : Block) (R δ v : ℝ) : Block :=
  fun i => y i / ((R*δ)*v)^weight i
def speed (y : Block) (R δ v : ℝ) : Block :=
  fun i => -((weight i : ℝ) * scaled y R δ v i) / v

private theorem coordinate {a c v : ℝ} (hc : c ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    HasDerivAt (fun x : ℝ => a / (c*x)^(n+1))
      (-(((n+1 : ℕ) : ℝ) * (a/(c*v)^(n+1))) / v) v := by
  have h := ((hasDerivAt_id' v).const_mul c).pow (n+1)
  have ne := mul_ne_zero hc hv
  have q := (hasDerivAt_const v a).div h (pow_ne_zero (n+1) ne)
  change HasDerivAt (fun x : ℝ => a / (c*x)^(n+1))
    ((0 * (c*v)^(n+1) - a * (((n+1 : ℕ) : ℝ) * (c*v)^(n+1-1) * (c*1))) /
      ((c*v)^(n+1))^2) v at q
  convert q using 1
  simp only [Nat.add_sub_cancel, pow_succ, zero_mul, zero_sub, mul_one]
  have en := pow_ne_zero n ne
  field_simp

theorem scaled_deriv {R δ v : ℝ} (y : Block) (hr : 0 < R)
    (hd : |δ| = 1) (hv : 0 < v) :
    HasDerivAt (scaled y R δ) (speed y R δ v) v := by
  have hδ : δ ≠ 0 := by intro h; rw [h,abs_zero] at hd; norm_num at hd
  apply hasDerivAt_pi.mpr
  intro i
  exact coordinate (a:=y i) (mul_ne_zero hr.ne' hδ) hv.ne' (i.val+1)

theorem scaled_bound {R δ v : ℝ} {y : Block} (hr : 0 < R) (hs : Small y R)
    (hd : |δ| = 1) (hv : 1/64 ≤ v) (i : Fin 49) :
    |scaled y R δ v i| ≤ radius := by
  have hv' : 0 < v := by linarith
  unfold scaled
  rw [abs_div,abs_pow,abs_mul,abs_mul,abs_of_pos hr,hd,mul_one,abs_of_pos hv']
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hs i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) ?_ (weight i)) (show 0 ≤ radius by unfold radius; positivity))
  nlinarith

theorem log_speed {R δ v : ℝ} {y : Block} (hr : 0 < R) (hs : Small y R)
    (hd : |δ| = 1) (hv : 1/64 ≤ v) :
    ‖v • speed y R δ v‖ ≤ 50 * radius := by
  have vp : 0 < v := by linarith
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 50 * radius by unfold radius; positivity)).mpr
  intro i
  have hi : (weight i : ℝ) ≤ 50 := by
    exact_mod_cast (show weight i ≤ 50 by unfold weight; omega)
  have e : (v • speed y R δ v) i = -((weight i : ℝ) * scaled y R δ v i) := by
    change v * (-((weight i : ℝ) * scaled y R δ v i) / v) = _
    field_simp
  rw [e, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul hi (scaled_bound hr hs hd hv i) (abs_nonneg _) (by norm_num)

def Controlled (f : Block → ℝ) :=
  ∀ z : Block, (∀ i, |z i| ≤ radius) → ∃ D : Block →L[ℝ] ℝ,
    HasFDerivAt f D z ∧ ‖D‖ ≤ 2^15

theorem controlled_along {R δ v : ℝ} {y : Block} (hr : 0 < R) (hs : Small y R)
    (hd : |δ| = 1) (hv : 1/64 ≤ v) {f : Block → ℝ} (hc : Controlled f) :
    ∃ d, HasDerivAt (f ∘ scaled y R δ) d v ∧ |v*d| < 1/(2:ℝ)^79 := by
  obtain ⟨D,hD,hb⟩ := hc _ (scaled_bound hr hs hd hv)
  have h := scaled_deriv y hr hd (show 0 < v by linarith)
  refine ⟨D (speed y R δ v), hD.comp_hasDerivAt v h, ?_⟩
  rw [← Real.norm_eq_abs, ← smul_eq_mul, ← map_smul]
  refine (D.le_of_opNorm_le hb _).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (log_speed hr hs hd hv) (by positivity)).trans_lt ?_
  norm_num [radius]

/-- The branch is chosen before the sign of the dilation. -/
structure Selected (b : ℝ) (t u : Block → ℝ) : Prop where
  ranges : ∀ z : Block, (∀ i, |z i| ≤ radius) →
    t z*b ≤ 0 ∧ 16/100 < |t z| ∧ |t z| < 27/100 ∧ 17/100 < u z ∧ u z < 1
  first : Controlled t
  second : Controlled u

theorem Selected.window {b R δ : ℝ} {y : Block} {t u : Block → ℝ}
    (branch : Selected b t u) (hr : 0 < R) (hs : Small y R) (hd : |δ| = 1) :
    Window b (t ∘ scaled y R δ) (u ∘ scaled y R δ) where
  bounds v hv := branch.ranges _ (scaled_bound hr hs hd hv.1)
  slopes v hv := by
    obtain ⟨T,hT,bT⟩ := controlled_along hr hs hd hv.1 branch.first
    obtain ⟨U,hU,bU⟩ := controlled_along hr hs hd hv.1 branch.second
    exact ⟨T,U,hT,hU,bT,bU⟩

#print axioms scaled_bound
#print axioms scaled_deriv
#print axioms log_speed
#print axioms controlled_along
#print axioms Selected.window
end
end JetWords.LowPlane
