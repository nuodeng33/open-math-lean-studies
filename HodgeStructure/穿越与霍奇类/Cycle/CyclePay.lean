import CycleCost

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}


theorem necessary (F : Modes r) (hm : 2 ≤ m) {x : Profile r} {c i : ℕ}
    (h : Pay F m x n c) (hi : i < n+r) (hc : c ≤ i) : read F x i = 0 := by
  have hd := (realized F hm x n c).mp h (i+(m+1)) (by omega)
  rw [shifted _ _ (by omega),← mul_assoc,← pow_add] at hd
  have ht := (pow_dvd_pow U (show c+m+1 ≤ i+(m+1) by omega)).trans hd
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)] at ht
  have hr := (pow_dvd_pow U (show 1 ≤ m-1 by omega)).trans (weights F m x i)
  rw [pow_one] at hr
  have hs := dvd_sub ht hr
  rw [sub_sub_cancel] at hs
  simpa [const] using Polynomial.X_dvd_iff.mp hs

theorem clears_iff (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (x : Profile r) (n : ℕ) :
    Pay F m x n (n+1) ↔ Wins F x n := by
  refine ⟨fun h i hi hl => necessary F (by omega) h (by omega) (by omega),?_⟩
  intro h
  apply (realized F (by omega) _ _ _).mpr
  intro j hj
  rcases lt_or_ge j (m+1) with e|e
  · exact dvd_mul_of_dvd_right (initial F x e) _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [add_comm (m+1) i,shifted _ _ (by omega),← mul_assoc,← pow_add]
  rcases le_or_gt i n with h'|h'
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₁ := weights F m x i
  have hz : read F x i = 0 := by
    have hu := h (i-n) (by omega) (by omega)
    rwa [Nat.add_sub_of_le h'.le] at hu
  rw [hz,show const 0 = 0 from map_zero _,sub_zero] at h₁
  obtain ⟨a,ha⟩ := h₁
  rw [ha,← mul_assoc,← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem more (F : Modes r) (hm : 2 ≤ m) {x : Profile r} {c d : ℕ}
    (h : Pay F m x n c) (hle : c ≤ d) : Pay F m x n d := by
  rw [realized F hm] at h ⊢
  exact fun k hk => (h k hk).trans (mul_dvd_mul (pow_dvd_pow U hle) (dvd_refl _))

end Renewal
end SpectralMenu
end
