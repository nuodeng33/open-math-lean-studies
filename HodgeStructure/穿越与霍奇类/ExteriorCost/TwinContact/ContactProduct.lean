import ContactBalance

namespace TwinContact
variable {R : Type*} [CommRing R] {q : ℕ} {t : R}

def branch (x h t : R) (q : ℕ) : Big R (2*q-1) :=
  slots _ (diagY x h q) + t • up _ (leftQ x h q)

def arrow (x h t : R) (q : ℕ) : Big R (2*q-1) :=
  down _ (rightP x h q) + t • slots _ (diagD h q)

theorem dual {n : ℕ} (ht : t*t=0) (A B C D : Big R n) :
    (A+t • B)*(C+t • D)=A*C+t • (A*D+B*C) := by
  rw [add_mul,mul_add,smul_mul_assoc,mul_add,mul_smul_comm,mul_smul_comm,
      smul_add,smul_smul,ht,zero_smul,add_zero,smul_add,add_assoc]

theorem branch_square (x h : R) (ht : t*t=0) (hq : 2≤q) :
    branch x h t q ^ 2 = (h*x^(2*q)) • (1:Big R (2*q-1)) := by
  rw [pow_two,branch,dual ht,link_left x h hq,smul_zero,add_zero,thick_square]

theorem commute (x h : R) (ht : t*t=0) (hq : 2≤q) :
    branch x h t q * arrow x h t q = arrow x h t q * branch x h t q := by
  rw [branch,arrow,dual ht,dual ht,link_right x h hq,balance_full x h hq,
      add_comm (slots _ (diagD h q) * _)]

end TwinContact
