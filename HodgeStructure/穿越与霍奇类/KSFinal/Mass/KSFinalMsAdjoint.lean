import KSFinalMsCoordinates

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


theorem put_adj (i j : I) (p : Fin n) (x y : Tensors I n) :
    dot x (put i j p y) = dot (put j i p x) y := by
  simp only [dot,put,mul_ite,ite_mul,mul_zero,zero_mul,← Finset.sum_filter]
  refine Finset.sum_bij' (fun t _ => Function.update t p j) (fun t _ => Function.update t p i)
    (by intro t _;simp) (by intro t _;simp) ?_ ?_ ?_
  · intro t ht
    rw [Function.update_idem,← (Finset.mem_filter.mp ht).2,Function.update_eq_self]
  · intro t ht
    rw [Function.update_idem,← (Finset.mem_filter.mp ht).2,Function.update_eq_self]
  intro t ht
  rw [Function.update_idem,← (Finset.mem_filter.mp ht).2,Function.update_eq_self]

theorem move_adj (i j : I) (x y : Tensors I n) :
    dot x (move i j y) = dot (move j i x) y := by
  rw [move_sum,move_sum,dot_sum,dot_comm _ y,dot_sum]
  exact Finset.sum_congr rfl fun p _ => (put_adj i j p x y).trans (dot_comm _ _)

theorem bracket (i j : I) (x : Tensors I n) :
    move j i (move i j x)-move i j (move j i x)=move j j x-move i i x := by
  unfold move
  rw [← action_commutator,Matrix.single_mul_single_same,Matrix.single_mul_single_same,one_mul]
  exact map_sub (linearAction x) _ _

theorem difference (i j : I) (x : Tensors I n) :
    size (move i j x)-size (move j i x)=dot x (move j j x)-dot x (move i i x) := by
  rw [size,size,← move_adj,← move_adj,← dot_sub,bracket,dot_sub]

def allMoves (x : Tensors I n) : ℚ := ∑ i, ∑ j, size (move i j x)

def exchange (x : Tensors I n) : Tensors I n := ∑ i, ∑ j, move j i (move i j x)

theorem exchange_size (x : Tensors I n) : dot x (exchange x)=allMoves x := by
  simp only [exchange,dot_sum,allMoves,size,move_adj]

end Mass
end
end KSFinal
