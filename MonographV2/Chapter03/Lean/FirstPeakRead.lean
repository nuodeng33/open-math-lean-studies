import FirstPeakScalar

/-! All four columns of the neutral section specialize coefficient by coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K] {A : ValuationSubring K}

theorem read_division (d : Division A) (ht : Centered d.T 12) (hy : Centered d.Y 32) :
    let a := d.transport A.subtype
    let b := d.transport (residue A)
    (∀ j, reads A (a.V.coeff j) (b.V.coeff j)) ∧
    (∀ j, reads A (a.W.coeff j) (b.W.coeff j)) ∧
    (∀ j, reads A (a.L.coeff j) (b.L.coeff j)) ∧
    (∀ j, reads A ((pOf a.Y a.T).coeff j) ((pOf b.Y b.T).coeff j)) := by
  have hp {S : Type} [CommRing S] (φ : A →+* S) :
      pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  dsimp only
  rw [Division.v _ ht,Division.v _ ht,Division.w _ hy ht,Division.w _ hy ht,
    Division.l' _ hy ht,Division.l' _ hy ht,hp,hp]
  exact ⟨read_polynomial _,read_polynomial _,read_polynomial _,read_polynomial _⟩

variable [CharZero K] [Algebra PencilField K] [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K}

theorem Model.read_columns (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation) :
    let T := sectionT Y w
    let b := trial (X^32) (shadow A w 0 0 0 0) (red A (entry Y w))
    (∀ j, reads A ((vOf Y T).coeff j) (b.V.coeff j)) ∧
    (∀ j, reads A ((wOf Y T).coeff j) (b.W.coeff j)) ∧
    (∀ j, reads A ((lOf Y T).coeff j) (b.L.coeff j)) ∧
    (∀ j, reads A ((pOf Y T).coeff j) ((pOf b.Y b.T).coeff j)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  let a := h.overW 0 0 0 0
  let d := trial h.overY a p
  have eq := read_division d (prefix_top h.overY a p) h.overY_top
  have up : d.transport A.subtype=input Y (sectionT Y w) (stub w 0 0 0 0) (entry Y w) := by
    have z := trial_map (rat A.subtype) h.overY_top a p
    change d.transport A.subtype=trial (h.overY.map A.subtype) (mapInput (rat A.subtype) a)
      (entry Y w) at z
    unfold a at z
    rw [h.overY_up,h.overW_up,trial,original_prefix h.center] at z
    exact z
  have down : d.transport (residue A)=trial (X^32) (shadow A w 0 0 0 0)
      (red A (entry Y w)) := by
    have z := trial_map (rat (residue A)) h.overY_top a p
    change d.transport (residue A)=trial (h.overY.map (residue A))
      (mapInput (rat (residue A)) a) (residue A p) at z
    unfold a at z
    rw [h.overY_down,h.overW_down,←red_of] at z
    exact z
  dsimp only at eq
  rw [up,down] at eq
  exact eq

#print axioms read_division
#print axioms Model.read_columns
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
