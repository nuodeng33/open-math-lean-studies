import KSFullContractSlotReduceSecond

namespace KSPairPoint
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (fibre)
open KSProductOpen (values drop word level presheaf)
open KSContractSlot (take takeDrop)
open KSProjection (Domain)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

def pt (k l : Fin 6) (p q : V) : space := (planeMap k p,planeMap l q)

theorem first (h : pt k l p q ∈ Ω) : planeMap k p ∈ side false Ω :=
  ⟨pt k l p q,h,rfl⟩

theorem second (h : pt k l p q ∈ Ω) : planeMap l q ∈ side true Ω :=
  ⟨pt k l p q,h,rfl⟩

def Sample (x : fibre k p M) (y : fibre l q N) (h : pt k l p q ∈ Ω)
    (s : values M false Ω) (t : values N true Ω) :=
  take false M k p (first h) s=x ∧ take true N l q (second h) t=y

theorem lowers {x : fibre k p M} {y : fibre l q N} (e : Ω ≤ Ψ)
    {h : pt k l p q ∈ Ω} {s : values M false Ψ} {t : values N true Ψ} (a : Sample x y (e h) s t) :
    Sample x y h (drop M false e s) (drop N true e t) :=
  ⟨(takeDrop false M (first h) (first (e h)) e s).trans a.1,
    (takeDrop true N (second h) (second (e h)) e t).trans a.2⟩

theorem simultaneous (x : fibre k p M) (y : fibre l q N) :
    ∃ U : Opened, ∃ h : pt k l p q ∈ U, ∃ s t, Sample x y h s t := by
  obtain ⟨O,m,u,rfl⟩ := KSValuation.imageRep k p M x
  obtain ⟨L,n,v,rfl⟩ := KSValuation.imageRep l q N y
  let U := around false O ⊓ around true L
  have h : pt k l p q ∈ U := ⟨m,n⟩
  have i : side false U ≤ O := (upper false inf_le_left).trans (contains false O)
  have j : side true U ≤ L := (upper true inf_le_right).trans (contains true L)
  exact ⟨U,h,M.val.map (homOfLE i).op u,N.val.map (homOfLE j).op v,
    TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE i) _ (first h) u,
    TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE j) _ (second h) v⟩

end
end KSPairPoint