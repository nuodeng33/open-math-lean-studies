import KSFullAnchorMarked

namespace KSAnchor
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (Cat Object)
open KSPin (R evaluate)
variable {p : V} {K L : Object p} {i : ℤ}

open KSConductor (mapped)
open KSValuation (atLift)
open KSCocycleRows (Row)

abbrev sees (k : Fin 6) (p : V) (A : Row) (i : ℤ) :=
  Nonempty (Mark ((mapped k p).obj A) i)

theorem toZero {k : Fin 6} {A : Row} (r : sees k p A i) :
    sees k p (A⟦i⟧) 0 := by
  have u : Nonempty (Mark ((mapped k p).obj A) (0+i)) := by rwa [zero_add]
  obtain ⟨a⟩ := u
  exact ⟨along (((mapped k p).commShiftIso i).app A).symm (reindex i 0 a)⟩

theorem nonzero (r : Mark K i) : ¬K.ExactAt i := by
  intro h
  rw [HomologicalComplex.exactAt_iff' K (i-1) i (i+1)
    (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨z,t⟩ := h r.y (r.closed _ rfl)
  have v := r.kills (i-1) (by omega) z
  erw [t,r.split] at v
  exact one_ne_zero v

end
end KSAnchor