module

public import AffineB.Coords

/-! Eliminating an arbitrary bad hypersurface from a square polynomial map. In the dominant case a nonzero rational polynomial in the outputs is a multiple of the prescribed input guard. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {m : ℕ}

theorem eliminate (F : Fin m → MP m) {g : MP m} (hg : g ≠ 0) :
    ∃ p : MP m, p ≠ 0 ∧ g ∣ MvPolynomial.aeval F p := by
  by_cases hF : AlgebraicIndependent ℚ F
  · have hb := hF.isTranscendenceBasis_of_trdeg_le_of_finite
      (IsTranscendenceBasis.mvPolynomial (Fin m) ℚ).cardinalMk_eq_trdeg.symm.le
    let A := Algebra.adjoin ℚ (Set.range F)
    have ha : Algebra.IsAlgebraic A (MP m) := hb.isAlgebraic
    obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) g).exists_ne_zero_dvd
      (mem_nonZeroDivisors_iff_ne_zero.mpr hg)
    have hm : r.val ∈ Algebra.adjoin ℚ (Set.range F) := r.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hm
    obtain ⟨p,hp⟩ := hm
    change MvPolynomial.aeval F p = r.val at hp
    refine ⟨p,?_,by rw [hp];exact hd⟩
    rintro rfl
    exact hr (Subtype.ext (hp.symm.trans (map_zero _)))
  rw [algebraicIndependent_iff] at hF
  push Not at hF
  obtain ⟨p,hp,hne⟩ := hF
  exact ⟨p,hne,hp.symm ▸ dvd_zero _⟩

def substitute {R : Type} [CommRing R] [Algebra ℚ R]
    (F : Fin m → MP m) (w : Fin m → R) := fun i => MvPolynomial.aeval w (F i)

theorem avoid (F : Fin m → MP m) {g : MP m} (hg : g ≠ 0) :
    ∃ p : MP m, p ≠ 0 ∧ ∀ {R : Type} [CommRing R] [Algebra ℚ R] (w : Fin m → R),
      MvPolynomial.aeval (substitute F w) p ≠ 0 → MvPolynomial.aeval w g ≠ 0 := by
  obtain ⟨p,hp,q,hq⟩ := eliminate F hg
  refine ⟨p,hp,fun {_} _ _ w hw he => hw ?_⟩
  unfold substitute
  rw [← MvPolynomial.comp_aeval_apply,hq,map_mul,he,zero_mul]

end
end MultiplicationBudget.AffineB
