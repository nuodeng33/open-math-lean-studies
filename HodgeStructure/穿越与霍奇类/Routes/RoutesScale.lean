import RoutesFloor

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem square_depth {n : V} (g : ∀ y, f d ∣ M.b n y) :
    f (d+d) ∣ M.q n := by
  induction d generalizing n with
  | zero => simp [f]
  | succ d ih =>
    obtain ⟨v,rfl⟩ := M.nd n (fun y => dvd_trans (f1 (by omega : 1 ≤ d+1)) (g y))
    have hu : ∀ y, f d ∣ M.b v y := by
      intro y
      have r := g y
      rw [f_sum,show f 1 = 5 by decide,mul_comm (f d),M.bm] at r
      exact (mul_dvd_mul_iff_left (by decide : (5:ℤ)≠0)).mp r
    rw [M.qm,show d+1+(d+1) = 2+(d+d) by omega,f_sum]
    exact mul_dvd_mul (dvd_refl (f 2)) (ih hu)

theorem scale_read (u : marks M a j x (f (j+d))) :
    ∀ y, f d ∣ M.b x.n y := by
  intro y
  have r := u.2.2 y
  rw [f_sum] at r
  exact (mul_dvd_mul_iff_left (f_ne j)).mp r

theorem double_dvd {z k : ℤ} (h : f d ∣ 2*z+f a*k) (l : d ≤ a) :
    f d ∣ z :=
  skip_two ((dvd_add_left (dvd_mul_of_dvd_left (f_le l) k)).mp h)

end Routes
