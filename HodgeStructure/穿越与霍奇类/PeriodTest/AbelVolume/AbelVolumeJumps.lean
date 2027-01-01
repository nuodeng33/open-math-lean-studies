import AbelVolumePeak

namespace AbelVolume
open Polynomial

variable {R : Type*} [CommRing R]

/-- A list with repetitions records the nonnegative local conductor multiplicities. -/
noncomputable def jumps : List R → R[X]
  | [] => 1
  | x :: xs => (1 + C x * X) * jumps xs

theorem linear_degree (x : R) : (1 + C x * X).natDegree ≤ 1 :=
  natDegree_add_le _ _ |>.trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem linear_top (x : R) : (1 + C x * X).coeff 1 = x := by
  rw [coeff_add, coeff_one, coeff_C_mul]
  simp

theorem jumps_degree (J : List R) : (jumps J).natDegree ≤ J.length := by
  induction J with
  | nil => simp [jumps]
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_comm, jumps]
      exact natDegree_mul_le.trans (Nat.add_le_add (linear_degree x) ih)

theorem jumps_top (J : List R) : (jumps J).coeff J.length = J.prod := by
  induction J with
  | nil => simp [jumps]
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_comm, jumps, List.prod_cons,
          coeff_mul_add_eq_of_natDegree_le (linear_degree x) (jumps_degree xs),
          linear_top, ih]

theorem jumps_integral (χ : R →+* R) (J : List R) (hn : ∀ x ∈ J, χ x = 1) :
    (jumps J).map χ = (1 + X) ^ J.length := by
  induction J with
  | nil => simp [jumps]
  | cons x xs ih =>
      rw [List.length_cons, jumps, Polynomial.map_mul, ih
        (fun y hy => hn y (List.mem_cons_of_mem x hy)), pow_succ']
      simp [hn x List.mem_cons_self]

end AbelVolume
