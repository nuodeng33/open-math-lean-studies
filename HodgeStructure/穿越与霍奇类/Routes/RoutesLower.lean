import RoutesCeiling

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem depth_ge (lt : j < a) (u : null M a j x)
    (g : period M a j x e) : (j+1)/2 ≤ e := by
  apply f_small
  apply (g _).mp
  have r := f_le (by omega : (j+1)/2 ≤ a)
  exact ⟨dvd_add (dvd_mul_of_dvd_right (axis lt u) _) (dvd_mul_of_dvd_left r _),
    dvd_mul_of_dvd_left r _,fun _ => dvd_mul_of_dvd_left (f_le (by omega)) _⟩

theorem polar (c : ℤ) (g : marks M a j x c) (y : Row V) :
    c ∣ pairing M a j y x := by
  unfold pairing
  rw [M.symm]
  have h : c ∣ f a * x.z * y.k := dvd_mul_of_dvd_left g.2.1 _
  exact dvd_sub (g.2.2 _) (dvd_add (dvd_mul_of_dvd_right g.1 _) h)

theorem first (M : Room V) (a j : ℕ) (x : Row V) :
    pairing M a j (start M) x = -(f a * x.z) := by
  simp [pairing,start,M.b0]

theorem last_step (lt : j < a) (g : period M a j x e)
    (u : null M a j y) (v : null M a j x) :
    f (max j e) ∣ pairing M a j y x := by
  rcases max_choice j e with h|h
  · rw [h]
    exact min_exp lt u v
  · rw [h]
    exact polar (f e) ((g _).mpr (dvd_refl _)) y

end Routes
