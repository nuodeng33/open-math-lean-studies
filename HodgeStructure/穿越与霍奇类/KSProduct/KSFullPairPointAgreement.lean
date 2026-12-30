import KSFullPairPointSmaller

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
variable {R : Type} [CommRing R] (φ : R →+* Local (pt k l p q))

def pureAt (h : pt k l p q ∈ Ω) (s : values M false Ω) (t : values N true Ω) :
    KSRawGerm.fibre φ (presheaf M N) :=
  KSRawGerm.image φ (presheaf M N) h (word M N s t)

theorem restricts (e : Ω ≤ Ψ) (h : pt k l p q ∈ Ω)
    (s : values M false Ψ) (t : values N true Ψ) :
    pureAt φ h (drop M false e s) (drop N true e t)=pureAt φ (e h) s t := by
  unfold pureAt
  erw [←KSProductOpen.narrowWord]
  exact KSRawGerm.germRes φ (presheaf M N) e h (word M N s t)

theorem agree {x : fibre k p M} {y : fibre l q N}
    {h : pt k l p q ∈ Ω} {t : pt k l p q ∈ Ψ}
    {s : values M false Ω} {u : values N true Ω}
    {r : values M false Ψ} {v : values N true Ψ}
    (a : Sample x y h s u) (b : Sample x y t r v) :
    pureAt φ h s u=pureAt φ t r v := by
  obtain ⟨J,e,f,m,c,d⟩ := intersection a b
  rw [←restricts φ e m s u,←restricts φ f m r v,c,d]

theorem pairing (x : fibre k p M) (y : fibre l q N) :
    ∃! w : KSRawGerm.fibre φ (presheaf M N),
      ∀ {U : Opened} (h : pt k l p q ∈ U) (s : values M false U) (t : values N true U),
      Sample x y h s t → w=pureAt φ h s t := by
  obtain ⟨U,h,s,t,m⟩ := simultaneous x y
  exact ⟨pureAt φ h s t,fun _ _ _ n => agree φ m n,fun _ e => e h s t m⟩

def pair (x : fibre k p M) (y : fibre l q N) :=
  Classical.choose (pairing φ x y).exists

theorem pairedAt (h : pt k l p q ∈ Ω) (s : values M false Ω) (t : values N true Ω) :
    pair φ (take false M k p (first h) s) (take true N l q (second h) t) =
      pureAt φ h s t :=
  Classical.choose_spec (pairing φ _ _).exists h s t ⟨rfl,rfl⟩

end
end KSPairPoint