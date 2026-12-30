import RoutesScale

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem excess (lt : j < a) (pos : 1 ≤ j) (u : null M a j x)
    (w : primitive M x) (g : marks M a j x (f e)) : e ≤ a + j - (j+1)/2 := by
  by_contra! bad
  have hi : a+1 ≤ e := by omega
  have hn : ∀ y, f (a-(j+1)/2+1) ∣ M.b x.n y := by
    apply scale_read (a:=a) (j:=j)
    have hl := f_le (by omega : j+(a-(j+1)/2+1) ≤ e)
    exact ⟨dvd_trans hl g.1,dvd_trans hl g.2.1,fun y => dvd_trans hl (g.2.2 y)⟩
  have hz := double_dvd (z:=x.z) (k:=x.k)
    (dvd_trans (f_le (by omega : a ≤ e)) g.1) le_rfl
  have hq : f (a+a+1) ∣ f j * M.q x.n := by
    have hh := mul_dvd_mul (dvd_refl (f j)) (square_depth hn)
    rw [←f_sum] at hh
    exact dvd_trans (f_le (by omega)) hh
  have hr : f (a+a+1) ∣ (read a x)^2 := by
    have hh := mul_dvd_mul g.1 g.1
    rw [←f_sum,←pow_two] at hh
    exact dvd_trans (f_le (by omega)) hh
  have he : f (a+a+1) ∣ f (a+a)*(x.k)^2 := by
    have eq : f (a+a)*(x.k)^2 = (read a x)^2 - 4*(f j*M.q x.n) := by
      unfold read
      rw [f_sum,u]
      ring
    rw [eq]
    exact dvd_sub hr (dvd_mul_of_dvd_right hq _)
  exact w ⟨dvd_trans (f1 (by omega : 1 ≤ a)) hz,five.dvd_of_dvd_pow (bump he),
    fun y => dvd_trans (f1 (by omega : 1 ≤ a-(j+1)/2+1)) (hn y)⟩

theorem depth_le (lt : j < a) (pos : 1 ≤ j) (u : null M a j x)
    (w : primitive M x) (g : period M a j x e) : e ≤ a + j - (j+1)/2 :=
  excess lt pos u w ((g _).mpr (dvd_refl _))

end Routes
