import RoutesIndex

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {u t i l d' : ℕ} {s : ℤ} {P : V}

theorem moved (m : fit j a e h t d i l) :
    f a * tail a e = f t * beta a e := by
  rw [m.loc,lift_beta]

theorem final_null (m : fit j a e h t d i l)
    (q : M.q P = f l * f i * (1+beta a e)) :
    null M a j (finish M a e j t d P) := by
  have u : f j*(f (d-j)^2*(f l*f i)) = f t^2 := by
    simp only [pow_two,←f_sum,m.main]
  simp only [null,finish,M.qm,q]
  linear_combination (1+beta a e)*u - f t * moved m

theorem meeting (m : fit j a e h t d i l)
    (b : M.b (aim M s) P = 1+f i*(2+beta a e)) :
    pairing M a j ⟨f h,aim M s,0⟩ (finish M a e j t d P) = f d := by
  simp only [pairing,finish,read,mul_zero,add_zero,moved m]
  rw [M.symm,M.bm,M.symm,b,←mul_assoc (f j),←f_sum,Nat.add_sub_of_le m.floor]
  have p : f d * f i = f h * f t := by rw [←f_sum,m.meet,f_sum]
  linear_combination (2+beta a e)*p

end Routes
