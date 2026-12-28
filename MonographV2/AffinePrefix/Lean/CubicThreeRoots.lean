import AffinePrefixTransform
import AffinePrefixCubicRoot
import Mathlib.Tactic.LinearCombination

/-! A real root turns the cubic into a linear and a quadratic factor.
Positivity of the discriminant means that the quadratic has two distinct
real roots and neither is the root already used. -/
namespace StructureCompetition.PrefixFamilies
noncomputable section
set_option maxHeartbeats 750000

def ThreeRoots (p : ℝ → ℝ) : Prop :=
  ∃ x y z : ℝ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p x = 0 ∧ p y = 0 ∧ p z = 0

def sexticCubic (θ : Parameters) (x : ℝ) :=
  20*x^3 - 15*θ.u*x^2 - 6*θ.v*x - θ.w

private def dc (A B x : ℝ) := 20*x^3 - 6*A*x - B
private def pairQ (A r x : ℝ) := x^2 + r*x + r^2 - 3*A/10

private lemma fact {A B r : ℝ} (h : dc A B r = 0) (x : ℝ) :
    dc A B x = 20*(x-r)*pairQ A r x := by
  unfold dc at h
  unfold dc pairQ
  linear_combination h

private lemma discriminant {A B r : ℝ} (h : dc A B r = 0) :
    8*A^3-5*B^2 = 20/3 * (6*A/5-3*r^2) * (10*r^2-A)^2 := by
  have hb : B = 20*r^3-6*A*r := (sub_eq_zero.mp h).symm
  rw [hb]
  ring

private theorem depressed_iff (A B : ℝ) :
    ThreeRoots (dc A B) ↔ 0 < 8*A^3-5*B^2 := by
  constructor
  · rintro ⟨r,y,z,hry,hrz,hyz,hr,hy,hz⟩
    have qy : pairQ A r y = 0 :=
      (mul_eq_zero.mp ((fact hr y).symm.trans hy)).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hry.symm))
    have qz : pairQ A r z = 0 :=
      (mul_eq_zero.mp ((fact hr z).symm.trans hz)).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hrz.symm))
    unfold pairQ at qy qz
    have sum : y+z+r=0 := by
      apply (mul_eq_zero.mp (show (y-z)*(y+z+r)=0 by linear_combination qy-qz)).resolve_left
      exact sub_ne_zero.mpr hyz
    have delta : 6*A/5-3*r^2=(y-z)^2 := by
      linear_combination -4*qy + (3*y-z+r)*sum
    have eval : 10*r^2-A=10/3*(r-y)*(r-z) := by
      linear_combination 10/3*qy + (10/3*(r-y))*sum
    rw [discriminant hr,delta,eval]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyz)))
      (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr hry)) (sub_ne_zero.mpr hrz)))
  intro hp
  obtain ⟨r,h⟩ := depressed_real_root (-3*A/10) (-B/20)
  have hr : dc A B r = 0 := by unfold dc;linear_combination 20*h
  rw [discriminant hr] at hp
  have hd : 0 < 6*A/5-3*r^2 := by
    by_contra! hh
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh) (sq_nonneg _))
  have ne : 10*r^2-A ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0),mul_zero] at hp
    exact lt_irrefl _ hp
  let s := Real.sqrt (6*A/5-3*r^2)
  let y := (-r+s)/2
  let z := (-r-s)/2
  have hs : s^2=6*A/5-3*r^2 := Real.sq_sqrt hd.le
  have qy : pairQ A r y = 0 := by unfold pairQ y;linear_combination hs/4
  have qz : pairQ A r z = 0 := by unfold pairQ z;linear_combination hs/4
  have hn (x) (hx : pairQ A r x = 0) : r ≠ x := by
    rintro rfl
    unfold pairQ at hx
    exact ne (by linear_combination 10/3*hx)
  have hne : y ≠ z := by
    have pos : 0 < s := Real.sqrt_pos.mpr hd
    unfold y z
    linarith
  exact ⟨r,y,z,hn y qy,hn z qz,hne,hr,by rw [fact hr,qy,mul_zero],
    by rw [fact hr,qz,mul_zero]⟩

theorem three_distinct_iff_disc (θ : Parameters) :
    ThreeRoots (sexticCubic θ) ↔ 0 < 8*(depressedA θ)^3-5*(depressedB θ)^2 := by
  have eq (x : ℝ) :
      sexticCubic θ (x+θ.u/4) = dc (depressedA θ) (depressedB θ) x := by
    unfold sexticCubic dc depressedA depressedB
    ring
  rw [←depressed_iff]
  constructor
  · rintro ⟨x,y,z,xy,xz,yz,a,b,c⟩
    refine ⟨x-θ.u/4,y-θ.u/4,z-θ.u/4,?_,?_,?_,?_,?_,?_⟩
    · exact fun h => xy (sub_left_inj.mp h)
    · exact fun h => xz (sub_left_inj.mp h)
    · exact fun h => yz (sub_left_inj.mp h)
    · rwa [←eq,sub_add_cancel]
    · rwa [←eq,sub_add_cancel]
    rwa [←eq,sub_add_cancel]
  rintro ⟨x,y,z,xy,xz,yz,a,b,c⟩
  exact ⟨x+θ.u/4,y+θ.u/4,z+θ.u/4,fun h => xy (add_right_cancel h),
    fun h => xz (add_right_cancel h),fun h => yz (add_right_cancel h),
    (eq x).trans a,(eq y).trans b,(eq z).trans c⟩

#print axioms three_distinct_iff_disc
end
end StructureCompetition.PrefixFamilies
