import KSFinalDiagonals

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


variable (p : Parameters d)

def mass : Fin 4 → ℚ := ![p.a*p.c,2*p.b*p.e,3*p.b*p.e,6*p.b*p.e]
def rate (i : Fin 4) := (mass p i)^2 * size d i
def block (i : Fin 4) := mass p i • col d i i

theorem rate_zero : rate p 0 = (p.a*p.c)^2 := by rw [rate,first_size,mul_one];rfl

theorem rate_bound :
    16*(rate p 1+rate p 2+rate p 3) < rate p 0 := by
  rw [rate_zero]
  have h1 : rate p 1=(2*p.b*p.e)^2*d := by
    rw [rate,show (1:Fin 4) = (0:Fin 3).succ by rfl,next_size]
    rfl
  have h2 : rate p 2=(3*p.b*p.e)^2 := by
    rw [rate,show (2:Fin 4) = (1:Fin 3).succ by rfl,next_size,
      show weight3 d 1=1 by rfl,mul_one]
    rfl
  have h3 : rate p 3=(6*p.b*p.e)^2 := by
    rw [rate,show (3:Fin 4) = (2:Fin 3).succ by rfl,next_size,
      show weight3 d 2=1 by rfl,mul_one]
    rfl
  rw [h1,h2,h3]
  linarith [p.dominates]

theorem mass_ne (i : Fin 4) : mass p i ≠ 0 := by
  have h := p.abc.ne'
  simp only [ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,he⟩ := h
  fin_cases i <;> norm_num [mass,ha,hb,hc,he]

theorem rate_pos (hd : 0 < d) (i : Fin 4) : 0 < rate p i := by
  have h : 0 < size d i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [first_size]
      norm_num
    rw [next_size,weight3]
    split <;> positivity
  exact mul_pos (sq_pos_of_ne_zero (mass_ne p i)) h

theorem block_square (i : Fin 4) :
    block p i * block p i = (-rate p i) • (1:QMat) := by
  rw [block,smul_mul_assoc,mul_smul_comm,col_square,rate]
  module

theorem total : constantPart p = ∑ i, block p i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (p.a*p.c) • P d + (_ + _ + _) = (p.a*p.c) • P d +
     ((2*p.b*p.e) • (U d 0 * V d 0) + ((3*p.b*p.e) • (U d 1 * V d 1) +
       (6*p.b*p.e) • (U d 2 * V d 2)))
  rw [add_assoc]

theorem block_commute (i j : Fin 4) :
    block p i * block p j = block p j * block p i := by
  rw [block,block,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    col_diagonal,smul_comm]

theorem total_commute (i : Fin 4) :
    constantPart p * block p i = block p i * constantPart p := by
  rw [total,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => block_commute p k i)

end Quartic
end
end KSFinal
