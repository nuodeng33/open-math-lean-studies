import RoutesSteps

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem positive {r : ℤ} (h : r ≠ 0) : 2 ≤ weight r := by
  have q := sq_pos_of_ne_zero h
  unfold weight
  omega

theorem pay {r : ℤ} (hn : r ≠ 0) (s : f d ∣ r) :
    weight (f d) ≤ weight r := by
  have q := positive hn
  apply Int.le_of_dvd (by omega : 0 < weight r)
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd s _)

theorem one_opt (lt : j < a) (pos : 1 ≤ j) (g : period M a j y e)
    (w : Walk M a j (start M) y 1 c v) :
    e ≤ j ∧ weight (f (a+e)) ≤ c ∧ c = v := by
  cases w with
  | more s t =>
    cases t with
    | endPt =>
      have h := one_cost lt pos g s.2.1 s.2.2.1
      exact ⟨one_bound lt pos g s.2.1 s.2.2.1, by
        simpa only [add_zero,rank] using pay s.2.2.2 h,by simp⟩

theorem cost_le (h : d ≤ e) : weight (f d) ≤ weight (f e) :=
  pay (f_ne _) (f_le h)

theorem factor25 (d : ℕ) : weight (f (d+1)) = 25*weight (f d) := by
  rw [f_sum, show f 1 = 5 by decide]
  unfold weight
  ring

end Routes
