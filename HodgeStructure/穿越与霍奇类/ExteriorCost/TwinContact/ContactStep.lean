import ContactBase

namespace TwinContact
variable {R : Type*} [CommRing R] {q i : ℕ}

theorem ascend (x h : R) (hi : i+1<q) :
    diagY x h q (i+1) * rightP x h q i = rightP x h q i * diagY x h q i ∧
    diagY x h q i * leftQ x h q i + leftQ x h q i * diagY x h q (i+1) = 0 := by
  have a : level q i = i+1 := by unfold level; omega
  have b : level q (i+1) = i+2 := by unfold level; omega
  have u : x^(2*q-(i+1))=x^(2*q-(i+2))*x := by
    rw [←pow_succ]
    congr 1
    omega
  unfold diagY rightP leftQ
  rw [a,b,ite_eq_left hi,ite_eq_left hi,u,pow_succ x (i+1)]
  constructor <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem switching (x h : R) (hq : 2≤q) (hi : i+1=q) :
    diagY x h q (i+1) * rightP x h q i = rightP x h q i * diagY x h q i ∧
    diagY x h q i * leftQ x h q i + leftQ x h q i * diagY x h q (i+1) = 0 := by
  have a : level q i = q := by unfold level; omega
  have b : level q (i+1) = q-1 := by unfold level; omega
  have u : x^q=x^(q-1)*x := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega)]
  unfold diagY rightP leftQ
  rw [a,b,show 2*q-q=q by omega, show 2*q-(q-1)=q+1 by omega,pow_succ x q,u,
    ite_eq_right (show ¬i+1<q by omega),ite_eq_left hi,
    ite_eq_right (show ¬i+1<q by omega),ite_eq_left hi]
  constructor <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem descend (x h : R) (hi : q<i+1) (hu : i+2<2*q) :
    diagY x h q (i+1) * rightP x h q i = rightP x h q i * diagY x h q i ∧
    diagY x h q i * leftQ x h q i + leftQ x h q i * diagY x h q (i+1) = 0 := by
  have a : level q i = 2*q-1-i := by unfold level; omega
  have b : level q (i+1) = 2*q-2-i := by unfold level; omega
  have u : x^(2*q-1-i)=x^(2*q-2-i)*x := by
    rw [←pow_succ]
    congr 1
    omega
  unfold diagY rightP leftQ
  rw [a,b,u,show 2*q-(2*q-1-i)=i+1 by omega,
    show 2*q-(2*q-2-i)=i+1+1 by omega,pow_succ x (i+1),
    ite_eq_right (show ¬i+1<q by omega),ite_eq_right hi.ne',
    ite_eq_right (show ¬i+1<q by omega),ite_eq_right hi.ne']
  constructor <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

end TwinContact
