import SeamColumn

namespace SeamTrace

variable {R : Type*} [Ring R]

def seam (n : ℕ → R) (B : R) (a i : ℕ) : ℕ → R
  | 0 => 0
  | j+1 => toe n i j + if j+2=a then
    toe n i j + if i=j+1 then B else 0 else 0

def col (n z : ℕ → R) (B : R) (a j : ℕ) :=
  tot (fun i => seam n B a i j * toe z j i) a

theorem extra (B : R) (z : ℕ → R) (j a : ℕ) (hj : j<a) :
    tot (fun i => (if i=j then B else 0) * toe z j i) a = B * z 0 := by
  have h (i : ℕ) : (if i=j then B else 0) * toe z j i =
      if i=j then B*z 0 else 0 := by
    by_cases h : i=j
    · subst i
      simp [toe]
    · simp [h]
  simp_rw [h]
  rw [point,ite_eq_left hj]

theorem sum_col (n z : ℕ → R) (B : R) (a j : ℕ) (hj : j+1<a) :
    col n z B a (j+1) =
       first n z + if j+2=a then first n z+B*z 0 else 0 := by
  by_cases h : j+2=a
  · simp only [col,seam,h,ite_true,add_mul]
    rw [tot_plus,tot_plus,diagonal n z a j hj,extra B z _ _ hj]
  · simp only [col,seam,h,ite_false,add_zero]
    exact diagonal n z a j hj

theorem before_last (n z : ℕ → R) (B : R) (a k : ℕ) (hk : k+1 < a) :
    tot (col n z B a) (k+1) = k • first n z := by
  induction k with
  | zero => simp [tot,col,seam,tot_zero]
  | succ k ih =>
    rw [tot, ih (by omega), sum_col n z B a k (by omega),
        ite_eq_right (show k+2 ≠ a by omega), add_zero, succ_nsmul]

theorem formula (n z : ℕ → R) (B : R) (a : ℕ) (ha : 2 ≤ a) :
    tot (col n z B a) a = a • first n z + B*z 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm 2 k]
  rw [tot, before_last n z B (k+2) k (by omega),
      sum_col n z B (k+2) k (by omega), ite_eq_left rfl, succ_nsmul,succ_nsmul]
  simp only [add_assoc]

end SeamTrace
