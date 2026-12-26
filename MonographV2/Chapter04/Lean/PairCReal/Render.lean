module

public import PairCReal.ToData

/-! PAIR-CHARTS. Uniform output caps for the two charts before taking closure. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

def primary (y : Data) (v : Auxiliary) := completed y + writeAux y.1 v
def output (y : Data) (v : Auxiliary) (g : ℝ[X]) : Ordinary :=
  (vec 24 (primary y v),vec 8 (H y.1+g))

lemma remainder_cap (p : Base) (x : MainRows) (w : Auxiliary) :
    (writeRows p x+writeAux p w).natDegree ≤ 16 := (realized_range p x w).1

lemma core_high (p : Base) (j : ℝ) : Head 24 (core p j) := by
  have ht := T_head p
  have h₁ : Head 24 (T p^2) := by rw [sq];exact ht.mul ht (by decide) (by decide)
  have h₂ := natDegree_C_mul_le j (T p*H p)
  have h₃ := (ht.mul (H_head p) (by decide) (by decide)).degree
  exact h₁.add (by omega)

lemma primary_head (y : Data) (v : Auxiliary) : Head 24 (primary y v) := by
  rw [primary,completed,add_assoc]
  exact (core_high _ _).add (by have := remainder_cap y.1 (rows y.2.1 y.2.2) v;omega)

lemma secondary_head (p : Base) (hg : g ∈ E) : Head 8 (H p+g) := by
  have hh : g.natDegree ≤ 4 := grow_E.cap _ hg
  exact (H_head p).add (by omega)

lemma output_fits (y : Data) (v : Auxiliary) (hg : g ∈ E) :
    Fits y (primary y v) (H y.1+g) := by
  rw [Fits,primary,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨old_mem _ _,hg⟩

lemma output_mem (hy : y ∈ regular) (v : Auxiliary) (hg : g ∈ E) :
    output y v g ∈ joint 24 8 Pair12 :=
  ⟨_,_,(output_fits y v hg).realized hy,(primary_head y v).degree.le,
    (secondary_head _ hg).degree.le,rfl⟩

end
end MultiplicationBudget.PairCReal
