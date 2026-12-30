import KfourInteger
import Mathlib.Algebra.Ring.Divisibility.Basic

namespace Kfour

def allowed (m r : ℤ) : Prop :=
  ∃ (a h j l z : ℤ) (c : ℚ), r = a*m^2 ∧ 2 ∣ (a*m)^2-a ∧
    25*c = l ∧ 45*c = 2*z ∧
    2*m ∣ 2*(a+m^2*h+10*j+l) + m*a*(1+5*m)

theorem recover {m r : ℤ} (ha : allowed m r) :
    ∃ a : ℤ, r = a*m^2 ∧ 2 ∣ a*(1-m) ∧ (Int.gcd m 10:ℤ) ∣ a := by
  obtain ⟨a,h,j,l,z,c,hr,hp,hl,hz,he⟩ := ha
  obtain ⟨k,hk⟩ := read_ten hl hz
  obtain ⟨w,hw⟩ := cancel_half hp he
  refine ⟨a,hr,(square_parity a m).mp hp,?_⟩
  have h1 := Int.gcd_dvd_left m 10
  have h2 := Int.gcd_dvd_right m 10
  have f : a = m*(w-m*h) - 10*(j+k) := by linear_combination hw - hk
  rw [f]
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem inverse {m r a : ℤ} (hr : r = a*m^2) (hp : 2 ∣ a*(1-m))
    (hd : (Int.gcd m 10:ℤ) ∣ a) : allowed m r := by
  obtain ⟨s,t,j,he⟩ := residue (a:=a) (Q:=1) (by simpa only [mul_one] using hd)
  have hpar := (square_parity a m).mpr hp
  obtain ⟨k,hk⟩ := hp
  refine ⟨a,0,3*s+10*t,0,0,0,hr,hpar,by simp,by simp,j+k+3*a*m,?_⟩
  linear_combination 2*he + m*hk

theorem exact_profile (m : ℕ) (r : ℤ) :
    allowed m r ↔ price m*(m:ℤ)^2 ∣ r := by
  constructor
  · intro h
    obtain ⟨a,ha,_,h⟩ := recover h
    have h' : price m ∣ a := by simpa [price,Int.gcd] using h
    rw [ha]
    exact mul_dvd_mul_right h' _
  · rintro ⟨k,hk⟩
    refine inverse (a:=price m*k) (by rw [hk];ring) ?_ ?_
    · rw [mul_right_comm];exact dvd_mul_of_dvd_left (low_even m) k
    · simp [price,Int.gcd]

end Kfour
