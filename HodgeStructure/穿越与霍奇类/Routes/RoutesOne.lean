import RoutesLower

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem one_bound (lt : j < a) (pos : 1 ≤ j) (g : period M a j x e)
    (u : null M a j x) (sep : apart M (start M) x) : e ≤ j := by
  by_contra! bad
  have w : marks M a j x (f (j+1)) := (g _).mpr (f_le bad)
  have hu := scale_read w
  have v := dvd_trans (f1 (by omega : 1 ≤ (j+1)/2)) (axis lt u)
  have r := sep (-x.k) 1 (by simpa [start] using v)
    (by simp [start]) (fun y => by simpa [start,M.b0,f] using hu y)
  exact (by decide : ¬(5:ℤ) ∣ 1) r.2

theorem one_cost (lt : j < a) (pos : 1 ≤ j) (g : period M a j x e)
    (u : null M a j x) (sep : apart M (start M) x) :
    f (a+e) ∣ pairing M a j (start M) x := by
  have lo := one_bound lt pos g u sep
  have r := double_dvd (z:=x.z) (k:=x.k) ((g (f e)).mpr (dvd_refl _)).1
    (lo.trans lt.le)
  rw [first,f_sum]
  exact dvd_neg.mpr (mul_dvd_mul (dvd_refl _) r)

theorem entry_cost (lt : j < a) (u : null M a j x) :
    f (a+(j+1)/2) ∣ pairing M a j (start M) x := by
  rw [first,f_sum]
  exact dvd_neg.mpr (mul_dvd_mul (dvd_refl _) (axis lt u))

end Routes
