import KSFullActualProductWeight

namespace KSRealStalk
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSPairPoint (pt)
open KSProductOpen (level values presheaf word)
open KSContractSlot (take)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

theorem common {z : space} (x y : Local z) :
    ∃ U : Opened, ∃ h : z ∈ U, ∃ f g : functions U, toLocal h f=x ∧ toLocal h g=y := by
  obtain ⟨O,t,a,rfl⟩ := TopCat.Presheaf.exists_germ_eq analytic.obj x
  obtain ⟨P,s,b,rfl⟩ := TopCat.Presheaf.exists_germ_eq analytic.obj y
  exact ⟨O ⊓ P,⟨t,s⟩,cut inf_le_left a,cut inf_le_right b,smaller _ _ _,smaller _ _ _⟩

theorem commuting {z : space} (x y : Local z) : x*y=y*x := by
  obtain ⟨U,h,f,g,rfl,rfl⟩ := common x y
  rw [←map_mul,←map_mul,mul_comm f g]

scoped instance commutes (z : space) : CommRing (Local z) where
  __ := (inferInstance : Ring (Local z))
  mul_comm := commuting

abbrev scalars (k l : Fin 6) (p q : V) := Local (pt k l p q)

def first (k l : Fin 6) (p q : V) : KSPin.R p →+* scalars k l p q :=
  value false k p (frame l q)

def second (k l : Fin 6) (p q : V) : KSPin.R q →+* scalars k l p q :=
  value true l q (frame k p)

abbrev box (k l : Fin 6) (p q : V) (M N : KSSite.Sheaves) :=
  KSBalanced.box (first k l p q) (second k l p q) (fibre k p M) (fibre l q N)

abbrev raw (k l : Fin 6) (p q : V) (M N : KSSite.Sheaves) :=
  KSRawGerm.fibre (RingHom.id (scalars k l p q)) (presheaf M N)

def tensor (x : fibre k p M) (y : fibre l q N) : raw k l p q M N :=
  KSPairPoint.pair (RingHom.id (scalars k l p q)) x y

end
end KSRealStalk