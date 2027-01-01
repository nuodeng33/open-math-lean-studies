import NodeSlantAction

namespace NodeSlant
noncomputable section

open Polynomial Function

variable {g r : ℕ}

def form (u v : Letter g) : ℚ :=
  ∑ k, (tag (e k) u * tag (f k) v - tag (f k) u * tag (e k) v)

theorem entry_e (i j k : Fin g) (t : ℚ) (v : Letter g) :
    entry i j t (e k) v =
      tag (e k) v + t * ((if k = i then tag (f j) v else 0) +
        (if k = j then tag (f i) v else 0)) := by
  simp [entry, e]

theorem entry_f (i j k : Fin g) (t : ℚ) (v : Letter g) :
    entry i j t (f k) v = tag (f k) v := by
  simp [entry, e, f]

theorem symplectic (i j : Fin g) (t : ℚ) (u v : Letter g) :
    ∑ k, (entry i j t (e k) u * entry i j t (f k) v -
      entry i j t (f k) u * entry i j t (e k) v) = form u v := by
  simp only [form, entry_e, entry_f, add_mul, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, ite_mul, zero_mul,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end
end NodeSlant
