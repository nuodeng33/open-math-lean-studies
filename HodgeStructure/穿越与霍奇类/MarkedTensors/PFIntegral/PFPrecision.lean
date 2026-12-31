import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Ring

namespace PFInt

variable {M : Type} [AddCommGroup M]

def Fits (P : M → Prop) (x : M) (a N : ℤ) : Prop := ∃ w, P (a • x - N • w)

theorem exact (P : M → Prop) (x : M) (a N m : ℤ)
    (pick : M →+ ℤ) (unit : pick x = 1)
    (zero : ∀ y, P y → m ∣ pick y)
    (hit : ∀ k : ℤ, P ((m*k) • x)) :
    Fits P x a N ↔ (Int.gcd m N : ℤ) ∣ a := by
  constructor
  · rintro ⟨w,hw⟩
    have h := zero _ hw
    rw [map_sub,map_zsmul,map_zsmul,unit,zsmul_eq_mul,zsmul_eq_mul,mul_one] at h
    have u := (Int.gcd_dvd_left m N).trans h
    have v := dvd_mul_of_dvd_left (Int.gcd_dvd_right m N) (pick w)
    obtain ⟨r,hr⟩ := u
    obtain ⟨s,hs⟩ := v
    refine ⟨r+s,?_⟩
    rw [mul_add,← hr,← hs]
    simp
  · rintro ⟨b,hb⟩
    refine ⟨(Int.gcdB m N * b) • x,?_⟩
    rw [hb,Int.gcd_eq_gcd_ab,← mul_zsmul,sub_eq_add_neg,← sub_zsmul]
    have h : (m * Int.gcdA m N + N * Int.gcdB m N)*b - N*(Int.gcdB m N*b)
        = m*(Int.gcdA m N*b) := by ring
    rw [h]
    exact hit _

theorem odd_mask {d I : ℤ} (hI : ∃ t : ℤ, I = 2*t+1)
    (P : M → Prop) (x : M) (a N : ℤ) (p q : M →+ ℤ)
    (px : p x = 1) (qx : q x = 1)
    (p0 : ∀ y, P y → d*I ∣ p y) (q0 : ∀ y, P y → 2*d ∣ q y)
    (hit : ∀ k : ℤ, P ((2*d*I*k) • x)) :
    Fits P x a N ↔ (Int.gcd (2*d*I) N : ℤ) ∣ a := by
  obtain ⟨t,ht⟩ := hI
  let L : M →+ ℤ := {
    toFun := fun y => I*q y + (1-I)*p y
    map_zero' := by simp
    map_add' := by intro u v; rw [map_add,map_add]; ring }
  apply exact P x a N (2*d*I) L _ _ hit
  · change I*q x+(1-I)*p x=1
    rw [px,qx];ring
  intro y hy
  obtain ⟨u,hu⟩ := p0 y hy
  obtain ⟨v,hv⟩ := q0 y hy
  refine ⟨v-t*u,?_⟩
  change I*q y+(1-I)*p y=2*d*I*(v-t*u)
  rw [hu,hv,ht]
  ring

theorem forced_nonzero (P : M → Prop) (x : M) {d : ℤ} (hd : 0<d)
    (q : M →+ ℤ) (qx : q x = 1) (q0 : ∀ y, P y → 2*d ∣ q y)
    (y : M) (h : q y = 0) : ¬ P (y + d • x) := by
  intro hy
  have e := q0 _ hy
  rw [map_add, map_zsmul,h,qx,zsmul_eq_mul,zero_add,mul_one] at e
  have k := Int.le_of_dvd hd e
  omega
end PFInt
