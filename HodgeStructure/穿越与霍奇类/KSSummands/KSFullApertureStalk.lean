import KSFullApertureFunctor

namespace KSAperture
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped KSRealStalk KSOctet KSSlit
variable (U : Domain) (M : Sheaves) {N : Sheaves} {Ω Ψ : Domain} {p : space}

theorem inside (h : p ∈ U) :
    IsIso ((atLift p).map (incl U M)) := by
  suffices Epi ((atLift p).map (incl U M)) by
    exact isIso_of_mono_of_epi _
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨O,t,f,rfl⟩ := KSSlit.imageRep (scalar p) M x
  let L : Domain := O ⊓ U
  let e : L ⟶ O := homOfLE inf_le_left
  have b : p ∈ L := ⟨t,h⟩
  let a : terms U M (op L) :=
    ⟨M.val.map e.op f,fun _ c m => (m c.2).elim⟩
  exact ⟨image p (extend U M) b a,
    (KSSlit.atGerm (scalar p) (incl U M) b a).trans (smaller M e b f)⟩

theorem outside (h : p ∉ U) : IsZero ((atLift p).obj (extend U M)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have c := (ModuleCat.mono_iff_injective ((atLift p).map (incl U M))).mp inferInstance
  have z (x : fibre p (extend U M)) : act p (incl U M) x=0 := by
    obtain ⟨O,t,f,rfl⟩ := KSSlit.imageRep (scalar p) (extend U M) x
    let y : terms U M (op O) := f
    exact (KSSlit.atGerm (scalar p) (incl U M) t f).trans (y.property p t h)
  exact ⟨fun x y => c ((z x).trans (z y).symm)⟩

end
end KSAperture