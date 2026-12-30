import KSFullCropFormal

namespace KSVanishing
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSConductor (mapped)

theorem zeroTest {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ) (i : ℤ) :
    QuasiIsoAt (0 : K ⟶ K) i ↔ K.ExactAt i := by
  rw [quasiIsoAt_iff_isIso_homologyMap,homologyMap_zero,exactAt_iff_isZero_homology]
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    rw [←cancel_mono (0 : K.homology i ⟶ K.homology i),zero_comp,Category.id_comp]
  intro t
  exact ⟨⟨0,t.eq_of_src _ _,t.eq_of_tgt _ _⟩⟩

theorem byStalk (k : Fin 6) (K : CochainComplex Sheaves ℤ) (i : ℤ)
    (h : ∀ p : V, ((mapped k p).obj K).ExactAt i) : K.ExactAt i := by
  rw [←zeroTest,quasiIsoAt_iff]
  apply KSEscape.exactTest k
  intro p
  have z : QuasiIsoAt ((mapped k p).map (0 : K ⟶ K)) i := by
    rw [Functor.map_zero,zeroTest]
    exact h p
  exact (quasiIsoAt_iff _ _).mp z

variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : KSLevel.Weight M}
    {S : KSRegular.Model M} {F : KSTranslate.Transport M} {X : V → M →+ M}

theorem sections (k : Fin 6) (a : KSDown.Stage S A X F) (i : ℤ)
    (h : ∀ p, KSCrop.solved S A X p i) : (object k a).ExactAt i := by
  apply byStalk k
  intro p
  exact (KSCrop.exactAt a.space (h p)).of_iso (KSConductor.identify k p a)

theorem transport {M N : CochainComplex Sheaves ℤ} (f : M ⟶ N) [QuasiIso f] (i : ℤ)
    (h : N.ExactAt i) : M.ExactAt i :=
  (quasiIsoAt_iff_exactAt' f i h).mp ((quasiIso_iff f).mp inferInstance i)

end
end KSVanishing