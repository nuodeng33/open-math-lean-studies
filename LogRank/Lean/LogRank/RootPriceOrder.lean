module

public import LogRank.RootPriceMoment

/-! A new Gram form may be selected separately on each row. Both moments are charged to the old form. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype V] [Fintype Z]
  {a : I → ℝ} {P : Matrix I U ℝ} {Q : Matrix I V ℝ}

def Weaker (P : Matrix I U ℝ) (Q : Matrix I V ℝ) : Prop :=
  ∀ v : I → ℝ, frame P v ⬝ᵥ frame P v ≤ frame Q v ⬝ᵥ frame Q v

theorem Weaker.entry (h : Weaker P Q) (i : I) :
    P i ⬝ᵥ P i ≤ Q i ⬝ᵥ Q i := by
  simpa [dotProduct,frame,ite_mul] using h (fun j => if i = j then 1 else 0)

def mixed (a : I → ℝ) (P : Matrix I U ℝ) (Q : Matrix I V ℝ) :=
  ∑ i, a i * ∑ j, a j * ((P i ⬝ᵥ P j) * (Q i ⬝ᵥ Q j))

theorem mixed_sum (a : I → ℝ) (P : Matrix I U ℝ) (Q : Matrix I V ℝ) :
    mixed a P Q = ∑ k, let w := fun i => a i * Q i k
                       frame P w ⬝ᵥ frame P w := by
  have core (w : I → ℝ) :
      frame P w ⬝ᵥ frame P w = ∑ i, ∑ j, w i * (w j * (P i ⬝ᵥ P j)) := by
    rw [frame_dot]
    apply sum_congr rfl
    intro i _
    rw [dotProduct_comm (P i),frame_dot,mul_sum]
    exact sum_congr rfl fun j _ => by rw [dotProduct_comm (P j)]
  simp only [mixed,core,mul_sum]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show Q i ⬝ᵥ Q j = ∑ k, Q i k * Q j k from rfl,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem Weaker.mixed_le (h : Weaker P Q) (a : I → ℝ) (D : Matrix I Z ℝ) :
    mixed a P D ≤ mixed a Q D := by
  rw [mixed_sum,mixed_sum]
  exact sum_le_sum fun k _ => h _

theorem mixed_swap (a : I → ℝ) (P : Matrix I U ℝ) (Q : Matrix I V ℝ) :
    mixed a P Q = mixed a Q P := by
  unfold mixed
  simp_rw [mul_comm (P _ ⬝ᵥ P _)]

theorem Weaker.second_le (h : Weaker P Q) (a : I → ℝ) : second a P ≤ second a Q := by
  have hh := h.mixed_le a P
  rw [mixed_swap a Q P] at hh
  simpa only [mixed,second,sq] using hh.trans (h.mixed_le a Q)

end LogRank.RootPrice
