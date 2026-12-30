import KSFullExtZeroFunctor

namespace KSExtZero
open CategoryTheory CategoryTheory.Limits Opposite KSSite KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (atLift fibre imageRep atGerm)
open scoped KSProbe
variable (k : Fin 6) (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : V}

theorem inside (h : planeMap k p ∈ U) :
    IsIso ((atLift k p).map (incl k U M)) := by
  suffices Epi ((atLift k p).map (incl k U M)) by
    exact isIso_of_mono_of_epi _
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨O,t,f,rfl⟩ := imageRep k p M x
  let L : Domain := O ⊓ U
  let e : L ⟶ O := homOfLE inf_le_left
  have b : planeMap k p ∈ L := ⟨t,h⟩
  let a : terms k U M (op L) :=
    ⟨M.val.map e.op f,fun _ c m => (m c.2).elim⟩
  exact ⟨KSValuation.image k p (extend k U M) b a,
    (atGerm k p (incl k U M) b a).trans (smaller k M e b f)⟩

theorem outside (h : planeMap k p ∉ U) : IsZero ((atLift k p).obj (extend k U M)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have c := (ModuleCat.mono_iff_injective ((atLift k p).map (incl k U M))).mp inferInstance
  have z (x : fibre k p (extend k U M)) : KSValuation.act k p (incl k U M) x=0 := by
    obtain ⟨O,t,f,rfl⟩ := imageRep k p (extend k U M) x
    let y : terms k U M (op O) := f
    exact (atGerm k p (incl k U M) t f).trans (y.property p t h)
  exact ⟨fun x y => c ((z x).trans (z y).symm)⟩

end
end KSExtZero