import KSFinalPgProfile

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

variable {P : Profile}

def atStep (P : Profile) (g i : ℕ) := P.start+1+((i*width P g:ℕ):ℤ)

theorem succ_step (P : Profile) (g i : ℕ) :
    atStep P g (i+1)=atStep P g i+width P g := by
  rw [atStep,atStep,Nat.succ_mul]
  omega

theorem progress (h : dense P g) (i : ℕ) (hi : i<P.rank) :
    i+1≤P.visible (atStep P g i) := by
  induction i with
  | zero =>
    rw [atStep,zero_mul,Int.natCast_zero,add_zero]
    exact P.after
  | succ i ih =>
    have hx := ih (by omega)
    rw [succ_step]
    by_cases ht : P.visible (atStep P g i)<P.rank
    · have := jumps h (by omega : 0<P.visible (atStep P g i)) ht
      omega
    have := P.monotone (by omega : atStep P g i ≤ atStep P g i+width P g)
    omega

theorem full (h : dense P g) :
    P.visible (atStep P g (P.rank-1))=P.rank := by
  have := P.nonzero
  have := progress h (P.rank-1) (by omega)
  exact le_antisymm (P.visible_le _) (by omega)

def spanLength (P : Profile) (g : ℕ) :=
  (P.rank-1)*width P g+1+P.delay+2*g

theorem span_upper (P : Profile) (g : ℕ) :
    spanLength P g≤P.rank*width P g+1 := by
  have hh : (P.rank-1)*width P g+width P g=P.rank*width P g := by
    rw [← Nat.succ_mul,show (P.rank-1).succ=P.rank by have := P.nonzero;omega]
  have he : P.delay+2*g≤width P g := by unfold width;omega
  unfold spanLength
  omega

end PolarGap
end KSFinal
