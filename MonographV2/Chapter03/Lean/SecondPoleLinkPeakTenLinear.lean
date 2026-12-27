import SecondPoleLinkPeakTenTransport
import FirstPeakTenthLinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]

/-- If the displacement in the odd column alone dominates the input,
rescale just that column. The quotient slots x,u need not be bounded. -/
theorem PeakData.ten_linear (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (ht : A.valuation w.t.fst≤1)
    (hk : A.valuation w.c.fst≤1) (hs : A.valuation w.s.fst<1)
    (hr : 1<A.valuation w.r.snd) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let v := A.valuation
  let u := w.r.snd
  have hu : u≠0 := v.pos_iff.mp (zero_lt_one.trans hr)
  have small {x : K} (hx : v x≤1) : v (x/u)<1 := by
    rw [map_div₀,div_lt_one₀ (zero_lt_one.trans hr)]
    exact hx.trans_lt hr
  have hb := small h.b
  have hg := small h.g
  have hp := small (h.ten_param hc)
  obtain ⟨hy,ey⟩ := h.ten_labels hr.le
  let z := fun j=>liftTo A _ (hy j)
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ hb.le,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ hg.le,
      0,liftTo A _ ht,0,liftTo A _ hk,liftTo A _ hs.le,1⟩
  let p := liftTo A _ hp.le
  let j := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  let l := (DualNumber.eps : DualNumber (ResidueField A))
  have dd (x : K) (b : v x≤1) : IsLocalRing.residue A (liftTo A x b)=red A x :=
    (red_of (liftTo A x b)).symm
  have up : peakFwd A.subtype q=peakJetCoordinates w u := by
    change (⟨w.a.fst,w.b.snd/u,w.d.fst,w.f.fst,w.g.snd/u,A.subtype 0,
      w.t.fst,A.subtype 0,w.c.fst,w.s.fst,A.subtype 1⟩ : RowInput K)=_
    rw [map_zero,map_one,peakJetCoordinates,show w.r.snd=u from rfl,div_self hu]
  have down : vary (peakFwd peakPrim (peakFwd (IsLocalRing.residue A) q)) l=
      ⟨1,0,j (red A w.d.fst),j (red A w.f.fst),0,0,j (red A w.t.fst),0,
        j (red A w.c.fst),0,l⟩ := by
    change vary (peakFwd j (peakFwd (IsLocalRing.residue A) q)) l=_
    simp only [vary,peakFwd,q,map_one,map_zero,dd,(reads.of_lt hb).2,(reads.of_lt hg).2,
      (reads.of_lt hs).2,ha,red_one,mul_zero,mul_one]
  have low : peakPrim (IsLocalRing.residue A p)=0 := by
    change j (IsLocalRing.residue A (liftTo A _ hp.le))=0
    rw [dd,(reads.of_lt hp).2,map_zero]
  have yz : peakPrim ∘ (IsLocalRing.residue A ∘ z)=Direction.single 0 := by
    have e : IsLocalRing.residue A ∘ z=Direction.single (red A ((y 29).snd/u)) := by
      rw [←ey]
      exact funext fun i=>dd _ (hy i)
    rw [e,(reads.of_lt (small h.second)).2]
    change j ∘ Direction.single 0=_
    funext i
    simp [Direction.single]
  have nl : l≠0 := fun f=>one_ne_zero (congrArg TrivSqZeroExt.snd f)
  apply Tenth.Linear.excluded (j (red A w.d.fst)) (j (red A w.f.fst))
    (j (red A w.t.fst)) (j (red A w.c.fst)) l nl
  apply (low_vector _ 0).mpr
  intro i hi
  have sol : peakJetFamily false (A.subtype ∘ z) (peakFwd A.subtype q)
      (A.subtype 0) (p:K) u i=0 := by
    rw [up]
    have k := h.jet_equations false w.x.fst u hu rfl i
    rw [peakJetFamily,Direction.family,piece,ite_eq_right (by decide),
      ite_eq_right (by omega),ite_eq_left hi] at k ⊢
    exact k
  have score := ten_reduce A false z q 0 p u hu i sol
  change Direction.family false (peakPrim ∘ (IsLocalRing.residue A ∘ z))
    (peakFwd peakPrim (peakFwd (IsLocalRing.residue A) q)) _ (peakPrim (IsLocalRing.residue A p)) l i=0 at score
  rw [Direction.family,yz,square_label,down,low,mul_zero,map_zero,zero_mul,add_zero,piece,
    ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_left hi] at score
  exact score

#print axioms PeakData.ten_linear
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
