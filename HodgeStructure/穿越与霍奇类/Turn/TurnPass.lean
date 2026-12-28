import TurnCost

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}


theorem compulsory {c : ℕ} (x : Profile r) (hm : 2 ≤ m)
    (h : Fits m x (n+(m+1)) c) (i : ℕ) (hi : i ≤ n) (hc : c ≤ i) :
    signal x i = 0 := by
  have hd := h (i+(m+1)) (by omega)
  rw [high _ (by omega),← mul_assoc,← pow_add] at hd
  have ht := (pow_dvd_pow U (show c+m+1 ≤ i+(m+1) by omega)).trans hd
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)] at ht
  have hr := (pow_dvd_pow U (show 1 ≤ m-1 by omega)).trans (residue m x i)
  rw [pow_one] at hr
  have hs := dvd_sub ht hr
  rw [sub_sub_cancel] at hs
  simpa [const] using Polynomial.X_dvd_iff.mp hs

theorem sufficient {c : ℕ} (x : Profile r) (hm : 1 ≤ m) (hb : n+1 ≤ c+(m-1))
    (h : ∀ i ≤ n, c ≤ i → signal x i = 0) : Fits m x (n+(m+1)) c := by
  intro j hj
  rcases lt_or_ge j (m+1) with e|e
  · exact dvd_mul_of_dvd_right (low x e) _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [add_comm (m+1) i,high _ hm,← mul_assoc,← pow_add]
  rcases lt_or_ge i c with h'|h'
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₁ := residue m x i
  rw [h i (by omega) h',show const 0 = 0 from map_zero _,sub_zero] at h₁
  obtain ⟨a,ha⟩ := h₁
  rw [ha,← mul_assoc,← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem baseline (x : Profile r) (hm : 1 ≤ m) (n : ℕ) : Fits m x (n+(m+1)) (n+1) :=
  sufficient x hm (by omega) (fun _ _ _ => by omega)

/-- An exact test for saving g units of pole order.
The calculation takes place on the actual sum of selected roots. -/
theorem save_iff (x : Profile r) (hm : 2 ≤ m) (hg : g < m) (hn : g ≤ n+1) :
    Fits m x (n+(m+1)) (n+1-g) ↔ Clears x g n :=
  ⟨fun h i hi h' => compulsory x hm h i hi (by omega),
    fun h => sufficient x (by omega) (by omega) fun i hi h' => h i hi (by omega)⟩

end SpectralMenu
end
