import KSFinalMsWitness

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


theorem row_exact (m l : ℕ) (hn : n=Fintype.card I*m+2*l)
    (t : Index I n) (i : I) (h : ∀ j, occurrences t j=m ∨ occurrences t j=m+2) :
    ∑ j, pairTerm t i j = tangent (Fintype.card I) m l (occurrences t i) := by
  have he : (n:ℚ)=(Fintype.card I:ℚ)*m+2*l := by exact_mod_cast hn
  simp only [pairTerm,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rcases h i with hi | hi
  · have h1 (j) : |(occurrences t j:ℚ) - (occurrences t i:ℚ)| =
        (occurrences t j:ℚ) - (occurrences t i:ℚ) :=
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast
        (show occurrences t i≤occurrences t j by have := h j; omega)))
    simp only [h1]
    simp only [Finset.sum_sub_distrib,occ_sumQ,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hi,he,tangent]
    ring
  have h1 (j) : |(occurrences t j:ℚ) - (occurrences t i:ℚ)| =
      (occurrences t i:ℚ) - (occurrences t j:ℚ) := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast
      (show occurrences t j≤occurrences t i by have := h j; omega)))
  simp only [h1]
  simp only [Finset.sum_sub_distrib,occ_sumQ,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hi,he,tangent,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem aggregate_exact (u : I→ℚ) (x : Tensors I n)
    (m : ℕ) (h : fixed u x) (hb : balanced m x) :
    ∑ t, (∑ i, ∑ j, pairTerm t i j) * x t ^2 = 2*allMoves x := by
  calc
    _ = ∑ i, ∑ j, ∑ t, pairTerm t i j * x t ^2 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (size (move i j x)+size (move j i x)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pair_sharp u i j x m h hb
    _ = _ := by
      simp only [Finset.sum_add_distrib,allMoves,two_mul]
      exact congrArg (_+·) Finset.sum_comm

theorem equal_cost (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x)
    (m l : ℕ) (hn : n=Fintype.card I*m+2*l) (hb : balanced m x) :
    cost u k x = floorTerm (Fintype.card I) m l * size x := by
  have hh : 2*(floorTerm (Fintype.card I) m l+n)*size x=2*allMoves x := by
    refine Eq.trans ?_ (aggregate_exact u x m h hb)
    rw [size,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← pow_two]
    by_cases hz : x t=0
    · simp [hz]
    rw [← total_tangent m l hn t]
    exact congrArg (· * x t ^2) (Finset.sum_congr rfl fun i _ =>
      (row_exact m l hn t i (hb _ hz)).symm)
  rw [cost_identity u hu k x h]
  linarith

end Mass
end
end KSFinal
