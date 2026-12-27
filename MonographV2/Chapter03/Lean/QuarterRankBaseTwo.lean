import QuarterRankMatrix
namespace MultiplicationBudget.BReflection.QuarterRank
open Matrix MvPolynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma map_rankD {R S:Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f:R→ₐ[ℚ]S) (b:Fin 10→R) : f (rankD b)=rankD (f∘b) := by
  unfold rankD
  rw [AlgHom.map_det]
  change (((rankB b).submatrix (fun i:Fin 3=>i) (fun j:Fin 3=>Fin.castLE (by decide :3≤5) j)).map f).det = _
  rw [←Matrix.submatrix_map,map_rankB]

/-- The original determinant is a nonzero rational polynomial (sample 152). -/
def rankDpoly : MvPolynomial (Fin 10) ℚ := rankD MvPolynomial.X
lemma rankDpoly_eval {E:Type} [Field E] [Algebra ℚ E] (b:Fin 10→E) :
    MvPolynomial.aeval b rankDpoly = rankD b := by
  unfold rankDpoly
  rw [map_rankD]
  congr 1
  funext j
  exact MvPolynomial.aeval_X _ _
lemma rankDpoly_ne : rankDpoly≠0 := by
  intro H
  have J := rankDpoly_eval (![1,2,3,4,5,6,7,8,9,10]:Fin 10→ℚ)
  rw [H,map_zero,rankD_sample] at J
  norm_num at J

theorem base_rank_le2 {E:Type} [Field E] [Algebra ℚ E] (b:Fin 10→E) (h:rankD b=0) : trRank (Set.range b)≤9 := by
  have hdep : ¬AlgebraicIndependent ℚ b := by
    intro hA
    have inj:=algebraicIndependent_iff_injective_aeval.mp hA
    have H:=rankDpoly_eval b
    rw [h] at H
    exact rankDpoly_ne (inj (H.trans (map_zero _).symm))
  have H:=rank_range_dep b hdep
  exact (ENat.lt_add_one_iff (by norm_num : (9:ℕ∞)≠⊤)).mp (show trRank (Set.range b)<9+1 from H)

#print axioms base_rank_le2
end
end MultiplicationBudget.BReflection.QuarterRank
