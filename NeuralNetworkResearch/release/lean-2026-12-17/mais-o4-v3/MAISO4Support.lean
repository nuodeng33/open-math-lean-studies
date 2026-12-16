import MAISO4Contact
import MAISO4Remainder

/-! # A *uniform* lower tangent for the full pair core -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def Quadratic (K : ℝ) : Prop :=
  ∀ a g b u v w, Shell a g b → Shell u v w →
    |v0 u v w - (v0 a g b + va a g b*(u-a)+vg a g b*(v-g)+vb a g b*(w-b))| ≤
       K*Deviation a g b u v w

theorem quadratic : ∃ K : ℝ, 0 ≤ K ∧ Quadratic K := by
  obtain ⟨K,hK,hh⟩ := rem_bound
  refine ⟨K,hK,?_⟩
  intro a g b u v w ha hu
  let S := Deviation a g b u v w
  let r := Real.sqrt S
  have hs : 0 ≤ S := by unfold S Deviation;positivity
  have hr : r^2 = S := Real.sq_sqrt hs
  have hit (t : ℝ) (ht : t^2 ≤ S) : |t/r| ≤ 1 ∧ t = r*(t/r) := by
    rcases hs.eq_or_lt with he | he
    · have hz : t = 0 := sq_eq_zero_iff.mp (le_antisymm (ht.trans he.ge) (sq_nonneg _))
      simp [hz]
    · have hp : 0 < r := Real.sqrt_pos.2 he
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,mul_div_cancel₀ _ hp.ne']
      exact ⟨by nlinarith [sq_abs t],rfl⟩
  obtain ⟨hx,hx'⟩ := hit (u-a) (by unfold S Deviation; nlinarith [sq_nonneg (v-g),sq_nonneg (w-b)])
  obtain ⟨hy,hy'⟩ := hit (v-g) (by unfold S Deviation; nlinarith [sq_nonneg (u-a),sq_nonneg (w-b)])
  obtain ⟨hz,hz'⟩ := hit (w-b) (by unfold S Deviation; nlinarith [sq_nonneg (u-a),sq_nonneg (v-g)])
  have h₀ (p j b : ℝ) (ho : Shell p j b) : 0 < p ∧ j < 0 :=
    ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ho.1.1,
     lt_of_le_of_lt ho.2.2.1 (by norm_num : (-1:ℝ)/2 < 0)⟩
  obtain ⟨hia,hig⟩ := h₀ _ _ _ ha
  obtain ⟨hiu,hiv⟩ := h₀ _ _ _ hu
  rw [v0_rem a g b u v w ((u-a)/r) ((v-g)/r) ((w-b)/r) r hia hig hiu hiv
     (by linarith only [hx']) (by linarith only [hy']) (by linarith only [hz']),
     add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg r),hr]
  exact (mul_le_mul_of_nonneg_left (hh _ _ _ _ _ _ _ _ _ ha hu hx hy hz) hs).trans_eq (mul_comm _ _)

def gap (x z : ℝ) := x^2/3+x*z+(255/256)*z^2

theorem contact {K q a g b u v w : ℝ}
    (hK : Quadratic K) (ha : Shell a g b) (hu : Shell u v w)
    (hb : 0 ≤ b) (hw : -1/1024 ≤ w) (ht : v+w ≤ 0)
    (hq : 0 ≤ q) (hp : q ≤ 1) :
    core q a g b + da q a g b*(u-a)+dg q a g b*(v-g)+db q a g b*(w-b)+
      q*(1-q)*gap (u-a) (w-b) - q^2*K*Deviation a g b u v w ≤ T q u v w := by
  have hg : g < 0 := lt_of_le_of_lt ha.2.2.1 (by norm_num : (-1:ℝ)/2 < 0)
  have hv : v < 0 := lt_of_le_of_lt hu.2.2.1 (by norm_num : (-1:ℝ)/2 < 0)
  have hu' : 1/2 ≤ u := hu.1.1
  have h₁ := U_touch hu' hb hw a
  have h₂ := u0_touch hg hv hb w
  have h₃ := (abs_le.mp (hK a g b u v w ha hu)).1
  have h₄ := V_floor (by linarith : 0 < u) hv ht
  have h₅ : b^2 + 2*b*(w-b) ≤ relu w ^ 2 := by
    rcases le_total 0 w with h|h
    · rw [relu,max_eq_right h]
      linarith only [sq_nonneg (w-b)]
    · rw [relu,max_eq_left h]
      linarith only [sq_nonneg b,mul_nonpos_of_nonneg_of_nonpos hb h]
  rw [T_eq hq hp,R,H_eq hv ht]
  unfold core da dg db gap
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  have hh := mul_nonneg hq (sub_nonneg.mpr hp)
  linarith only [mul_le_mul_of_nonneg_left h₁ hh,mul_le_mul_of_nonneg_left h₂ hh,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg q),mul_le_mul_of_nonneg_left h₄ (sq_nonneg q),
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg (1-q))]

#print axioms quadratic
#print axioms contact

end
end MAIS.O4.Endpoint
