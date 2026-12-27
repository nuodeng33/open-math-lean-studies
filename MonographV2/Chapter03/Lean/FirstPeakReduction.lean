import FirstPeakTransport
import FirstPeakLeaders

/-! Reduction of the monic prefix on an arbitrary high chart. The
change in the cubic slot vanishes on both small-coordinate charts,
even when the multiplier giving this change has a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 33000
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

def liftTo (A : ValuationSubring K) (z : K) (e : A.valuation z≤1) : A :=
  ⟨z,A.mem_of_valuation_le_one z e⟩

def shadow (A : ValuationSubring K) (w : RowInput K) (t c s r : K) :
    RowInput (ResidueField A) :=
  ⟨red A w.a,red A w.b,red A w.d,red A w.f,red A w.g,0,red A t,0,red A c,red A s,red A r⟩

namespace Model
variable (h : Model A.valuation Y w)

def overY (h : Model A.valuation Y w) :=
  NormalB.target (fun j => liftTo A (Y.coeff j.val) (h.small j).le)

def overW (h : Model A.valuation Y w) (t c s r : A) : RowInput A :=
  ⟨liftTo A w.a h.a,liftTo A w.b h.b,liftTo A w.d h.d,liftTo A w.f h.f,liftTo A w.g h.g,
    0,t,0,c,s,r⟩

theorem overY_top : Centered h.overY 32 := NormalB.target_top _

theorem overY_up : h.overY.map A.subtype=Y := by
  rw [overY,NormalB.target_map]
  exact NormalB.centered_series h.center

theorem overY_down : h.overY.map (residue A)=(X: (ResidueField A)[X])^32 := by
  let a := fun j : Fin 31 => liftTo A (Y.coeff j.val) (h.small j).le
  have hz : residue A ∘ a=0 := by
    funext j
    change residue A (a j)=0
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact h.small j
  change (NormalB.target a).map _=_
  rw [NormalB.target_map,hz]
  simp [NormalB.target,NormalB.series]

section
variable [Algebra ℚ A]

theorem overW_up (t c s r : A) :
    mapInput (rat A.subtype) (h.overW t c s r)=stub w t c s r := by
  simp only [mapInput,overW,map_zero]
  rfl

theorem overW_down [CharZero (ResidueField A)] (t c s r : A) :
    mapInput (rat (residue A)) (h.overW t c s r)=shadow A w t c s r := by
  have e (z : K) (hz : A.valuation z≤1) : residue A (liftTo A z hz)=red A z :=
    (red_of (liftTo A z hz)).symm
  simp only [mapInput,overW,map_zero]
  change (⟨residue A (liftTo A w.a h.a),residue A (liftTo A w.b h.b),
    residue A (liftTo A w.d h.d),residue A (liftTo A w.f h.f),residue A (liftTo A w.g h.g),
    0,residue A t,0,residue A c,residue A s,residue A r⟩ : RowInput (ResidueField A))=_
  simp only [shadow,e,red_of]

include h in
theorem reduced_slope [CharZero (ResidueField A)] (p : A) (hp : (p:K)=entry Y w) :
    slopeExpr (X^32) (shadow A w 0 0 0 0) (residue A p)=0 := by
  let φ := rat A.subtype
  let ψ := rat (residue A)
  have e : slopeExpr h.overY (h.overW 0 0 0 0) p=0 := by
    apply Subtype.ext
    change φ (slopeExpr h.overY (h.overW 0 0 0 0) p)=φ 0
    rw [slope_map φ h.overY_top,map_zero]
    change slopeExpr (h.overY.map A.subtype) (mapInput (rat A.subtype) (h.overW 0 0 0 0))
      (p:K)=0
    rw [h.overY_up,h.overW_up,hp]
    exact h.actual_slope _ _ _ _
  have q := congrArg ψ e
  rw [slope_map ψ h.overY_top,map_zero] at q
  change slopeExpr (h.overY.map (residue A)) (mapInput (rat (residue A)) (h.overW 0 0 0 0))
      (residue A p)=0 at q
  rw [h.overY_down,h.overW_down] at q
  exact q

end

variable [Algebra PencilField K]
@[instance_reducible] def ringStructure (hc : CenteredAtZero A.valuation) : Algebra ℚ A :=
  let φ := (baseMap K).comp (C.comp (algebraMap ℚ (L 31)))
  (φ.codRestrict A fun _ => A.mem_of_valuation_le_one _ (hc.bound _)).toAlgebra

include h in
theorem prefix_small (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a<1)
    (hb : A.valuation w.b<1) : A.valuation (entry Y w)<1 := by
  let _ : Algebra ℚ A := ringStructure hc
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  let w' := shadow A w 0 0 0 0
  have a : w'.a=0 := (red_vanish h.a).mpr ha
  have b : w'.b=0 := (red_vanish h.b).mpr hb
  obtain ⟨oh,ol,k,j,_⟩ := Small.leaders w' a b rfl rfl
  have he : slopeExpr (X^32) w' (residue A p)=0 := h.reduced_slope p rfl
  dsimp only [slopeExpr] at he
  simp only [oh,ol,k,j,mul_zero,zero_mul,sub_zero,add_zero] at he
  have hz := sq_eq_zero_iff.mp he
  rw [residue_eq_zero_iff,A.valuation_lt_one_iff] at hz
  exact hz

#print axioms overY_up
#print axioms overY_down
#print axioms overW_down
#print axioms reduced_slope
#print axioms prefix_small
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
