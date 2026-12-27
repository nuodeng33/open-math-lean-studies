import SixthPacketCompare
import SixthPacketCenter

/-! Separate the remaining hypothesis on the normalized branches from
the arithmetic of their pullback to the actual ordered chart. No counts
or multiplicities of the chart are included among the hypotheses. -/
namespace MF25.ReflectionSixthPacket.Chart
open MultiplicationBudget PowerSeries
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

structure Branches (K : Type) [Field K] where
  v : K
  hv : v≠0
  row : Fin 4 → Normal K⟦X⟧
  W : Fin 4 → K⟦X⟧
  T : Fin 4 → K⟦X⟧
  orders : ∀ i, (row i).w=X^(wOrder i)*W i
  unit : ∀ i, constantCoeff (W i)≠0
  distinct : ∀ i j, wOrder i=wOrder j → constantCoeff (W i)=constantCoeff (W j) → i=j
  vOrder : ∀ i, ∃ U : K⟦X⟧, (row i).V=X^4*U ∧ constantCoeff U≠0
  eOrder : ∀ i, ∃ U : K⟦X⟧, (row i).e=X^(if i.val<2 then 1 else 4)*U ∧ constantCoeff U≠0
  relation : ∀ i, T i*X^3*C v^2=(row i).w^2*(row i).V

namespace Branches
variable {K E : Type} [Field K] [Field E] (d : Branches K)
    (ι : K⟦X⟧ →+* E) (hi : Function.Injective ι)

def direction := ι ((X:K⟦X⟧)^15)*ι (C d.v)
def coordinates (i : Fin 4) (z : K⟦X⟧) : Normal E :=
  let p := d.row i
  let s := fun a : K⟦X⟧ => ι (a.subst z)
  ⟨s p.a,s p.b,s p.d,s p.V,s p.e,s p.t,s p.u,s p.c,s p.s,s p.r,s p.p,s p.w⟩

theorem side_order (i : Fin 4) :
    ∃ W : K⟦X⟧, (d.row i).w=X^(wOrder i)*W ∧ constantCoeff W≠0 :=
  ⟨d.W i,d.orders i,d.unit i⟩

include hi in
theorem mapped_ne {r : K⟦X⟧} (hr : r≠0) : ι r≠0 :=
  fun h => hr (hi (h.trans (map_zero ι).symm))

include hi in
theorem direction_ne : d.direction ι ≠ 0 :=
  mul_ne_zero (mapped_ne ι hi (pow_ne_zero 15 X_ne_zero))
    (mapped_ne ι hi (fun h => d.hv (by simpa using congrArg constantCoeff h)))

include hi in
theorem coordinate_ne {z : K⟦X⟧} (hz : constantCoeff z=0) (hn : z≠0)
    {a : K⟦X⟧} {n : ℕ} (h : ∃ U : K⟦X⟧, a=X^n*U ∧ constantCoeff U≠0) :
    ι (a.subst z)≠0 := by
  obtain ⟨U,rfl,hU⟩ := h
  apply mapped_ne ι hi
  have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  rw [subst_mul hs,subst_pow hs,subst_X hs]
  apply mul_ne_zero (pow_ne_zero _ hn)
  intro e
  apply hU
  rw [←constant_substitute z U hz,e,map_zero]

include hi in
theorem same_parameter (i : Fin 4) (z : K⟦X⟧) (hz : constantCoeff z=0)
    (hn : z≠0) :
    Rel (d.direction ι) (ι z) (d.coordinates ι i z) ↔
      (d.T i).subst z = ((X:K⟦X⟧)^15)^2 := by
  constructor
  · intro h
    have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
    have he := congrArg (fun p : K⟦X⟧ => p.subst z) (d.relation i)
    change (d.T i*X^3*C d.v^2).subst z=((d.row i).w^2*(d.row i).V).subst z at he
    rw [subst_mul hs,subst_mul hs,subst_mul hs,subst_pow hs,subst_pow hs,
      subst_pow hs,subst_X hs,subst_C] at he
    have hu : (C d.v:K⟦X⟧)≠0 := fun h => d.hv (by simpa using congrArg constantCoeff h)
    apply mul_right_cancel₀ (pow_ne_zero 3 hn)
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    have eq : (d.T i).subst z*z^3*C d.v^2 =
        ((d.row i).w.subst z)^2*(d.row i).V.subst z := he
    rw [eq]
    apply hi
    simp only [map_mul,map_pow]
    change (ι ((X:K⟦X⟧)^15)*ι (C d.v))^2*ι z^3=
      ι ((d.row i).w.subst z)^2*ι ((d.row i).V.subst z) at h
    rw [←h,mul_pow,map_pow]
    ring
  · exact parameter_relation ι d.v _ _ _ _ (d.relation i) hz

variable [CharZero K] [IsAlgClosed K]

theorem point_nonzero (s : SeriesSolutions d.T) : s.2.val≠0 := by
  apply parameter_nonzero _ s.2.property.2
  obtain ⟨P,_,hp,h0,_⟩ := packet_parameter s.1 d.v d.hv _ _ _
    (d.side_order s.1) (d.vOrder s.1) (d.relation s.1)
  rw [←hp,map_pow,h0,zero_pow (show branchOrder s.1≠0 by unfold branchOrder;omega)]

def evaluate (s : SeriesSolutions d.T) : E × Normal E :=
  (ι s.2.val,d.coordinates ι s.1 s.2.val)

include hi in
theorem evaluate_injective : Function.Injective (d.evaluate ι) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  have hZ : ι z.val=ι w.val := congrArg Prod.fst he
  have hw : ι ((d.row i).w.subst z.val)=ι ((d.row j).w.subst w.val) :=
    congrArg (fun a => a.2.w) he
  have eq := hi hZ
  rw [←eq,d.orders i,d.orders j] at hw
  have hne : z.val≠0 := d.point_nonzero ⟨i,z⟩
  have hij := distinct_branch d.W d.unit d.distinct z.property.1 hne (hi hw)
  subst j
  have hzw : z=w := Subtype.ext eq
  subst w
  rfl

#print axioms direction_ne
#print axioms coordinate_ne
#print axioms same_parameter
#print axioms point_nonzero
#print axioms evaluate_injective
end Branches
end
end MF25.ReflectionSixthPacket.Chart
