import RoutesBudget

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem two_opt (lt : j < a) (g : period M a j y e)
    (w : Walk M a j (start M) y (l+2) c v) :
    let r := weight (f (a+(j+1)/2))
    let s := weight (f (max j e))
    r+s ≤ c ∧ r*s ≤ v ∧ (0 < l → r+s < c ∧ r*s < v) := by
  dsimp only
  cases w with
  | @more _ b _ _ C D edge path =>
    obtain ⟨h,k,q⟩ := tail_bound lt g path
    have b0 : weight (f (a+(j+1)/2)) ≤ rank M a j (start M) b := pay edge.2.2.2 (entry_cost lt edge.2.1)
    have b1 := positive (f_ne (a+(j+1)/2))
    have b2 := positive (f_ne (max j e))
    refine ⟨add_le_add b0 h,mul_le_mul b0 k (by omega) (by omega),?_⟩
    intro p
    obtain ⟨h',k'⟩ := q p
    exact ⟨add_lt_add_of_le_of_lt b0 h',
       lt_of_lt_of_le (mul_lt_mul_of_pos_left k' (by omega : 0 < weight (f (a+(j+1)/2))))
          (mul_le_mul_of_nonneg_right b0 (by omega : 0 ≤ D))⟩

theorem limits (lt : j < a) (pos : 1 ≤ j) (g : period M a j y e)
    (w : Walk M a j x y l c v) : (j+1)/2 ≤ e ∧ e ≤ a+j-(j+1)/2 :=
  ⟨depth_ge lt (endpoint w).1 g,depth_le lt pos (endpoint w).1 (endpoint w).2 g⟩

end Routes
