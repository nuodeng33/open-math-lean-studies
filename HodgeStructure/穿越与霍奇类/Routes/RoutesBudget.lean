import RoutesRates

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem tail_bound (lt : j < a) (g : period M a j y e)
    (w : Walk M a j x y (l+1) c v) :
    weight (f (max j e)) ≤ c ∧ weight (f (max j e)) ≤ v ∧
    (0 < l → weight (f (max j e)) < c ∧ weight (f (max j e)) < v) := by
  induction l generalizing x c v with
  | zero =>
    cases w with
    | more s t =>
      cases t with
      | endPt =>
        have b := pay s.2.2.2 (last_step lt g s.1 s.2.1)
        simp only [add_zero,mul_one,rank]
        exact ⟨b,b,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | succ l ih =>
    cases w with
    | @more _ b0 _ _ a1 b1 s t =>
      obtain ⟨h,k,_⟩ := ih t
      have h0 : 2 ≤ rank M a j x b0 := positive s.2.2.2
      have d0 := positive (f_ne (max j e))
      have u := lt_mul_of_one_lt_left (by omega : 0 < b1)
        (by omega : 1 < rank M a j x b0)
      exact ⟨by omega,by omega,fun _ => ⟨by omega,by omega⟩⟩

end Routes
