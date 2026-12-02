import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MF25.FirstGapConics
variable {K : Type*} [CommRing K]

theorem raw_conic (x y z : K) (h : 1280*z^2 = 441*x^2-840*x*y-240*y^2) :
    5*((16*z)^2+3*(4*y+7*x)^2) = 1176*x^2 := by
  linear_combination h

theorem corrected_conic (x y z : K) (h : 320*z^2 = -21*x^2-160*x*y+240*y^2) :
    80*((3*y-x)^2-3*(2*z)^2) = 143*x^2 := by
  linear_combination (-3)*h

/-- A single integral descent covers both constant conics. The hypotheses
on the binary form and the two coefficients are all tested in F₅. -/
theorem five_descent (c d m u v w : ℤ)
    (hm : (m : ZMod 5) ≠ 0) (hd : (d : ZMod 5) ≠ 0)
    (hc : ∀ i j : ZMod 5, i^2+(c : ZMod 5)*j^2=0 → i=0 ∧ j=0)
    (h : 5*d*(u^2+c*v^2)=m*w^2) : (5:ℤ) ∣ u ∧ (5:ℤ) ∣ v ∧ (5:ℤ) ∣ w := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : (5 : ZMod 5) = 0 := by decide
  have h₀ := congrArg (fun n : ℤ => (n : ZMod 5)) h
  push_cast at h₀
  have hw : (w : ZMod 5)=0 := by
    have hh : (m:ZMod 5) * (w:ZMod 5)^2 = 0 := by simpa only [five, zero_mul] using h₀.symm
    exact pow_eq_zero ((mul_eq_zero.mp hh).resolve_left hm)
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  have h₁ : d*(u^2+c*v^2)=5*(m*a^2) := by
    norm_num at ha
    rw [ha] at h
    nlinarith only [h]
  have h₂ := congrArg (fun n : ℤ => (n : ZMod 5)) h₁
  push_cast at h₂
  have hz : (d:ZMod 5)*((u:ZMod 5)^2+(c:ZMod 5)*(v:ZMod 5)^2)=0 := by simpa only [five, zero_mul] using h₂
  obtain ⟨hu,hv⟩ := hc _ _ ((mul_eq_zero.mp hz).resolve_left hd)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp hu,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp hv,⟨a,ha⟩⟩

theorem raw_descent (u v w : ℤ) (h : 5*(u^2+3*v^2)=1176*w^2) :
    (5:ℤ) ∣ u ∧ (5:ℤ) ∣ v ∧ (5:ℤ) ∣ w := by
  exact five_descent 3 1 1176 u v w (by decide) (by decide) (by decide) (by simpa using h)

theorem corrected_descent (u v w : ℤ) (h : 80*(u^2-3*v^2)=143*w^2) :
    (5:ℤ) ∣ u ∧ (5:ℤ) ∣ v ∧ (5:ℤ) ∣ w := by
  exact five_descent (-3) 16 143 u v w (by decide) (by decide) (by decide)
    (by linear_combination h)

#print axioms raw_conic
#print axioms corrected_conic
#print axioms raw_descent
#print axioms corrected_descent
end MF25.FirstGapConics
