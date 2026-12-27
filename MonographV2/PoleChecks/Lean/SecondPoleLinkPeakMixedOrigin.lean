import SecondPoleLinkPeakJetCharts
import FirstPeakSixHead
import FirstPeakLayerApply
import FirstPeakLayerInitial
import SecondFiniteScaleLift
import SecondPoleLinkRows
import SecondPoleLinkPeakPacketEnd
import FirstPeakSixMixedActual
import SecondOriginalShiftRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegular (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

def peakRegularRow (w : RowInput (DualNumber K)) : RowInput K :=
  ⟨w.a.fst,w.b.snd,w.d.fst,w.f.fst,w.g.snd,w.x.fst,w.t.fst,w.u.fst,w.c.fst,w.s.fst,w.r.snd⟩

theorem PeakData.regular_x (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : A.valuation w.x.fst≤1) : A.valuation w.x.fst<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := peak_scale_exists A.valuation y w
  have H := m.jet_limit h hc ha hf ht hk false w.x.fst hx rfl
  have hn : (peakResidual A w o).f≠0 := fun he=>((red_vanish hf.le).mp he).ne hf
  obtain ⟨u,b,g,p,r,d,s,t⟩ := Direction.Regular.classify H rfl hn (m.live h)
  by_contra! e
  have l := hx.antisymm e
  have nz := A.valuation.ne_zero_iff.mp (l.trans_ne one_ne_zero)
  have inv : A.valuation w.x.fst⁻¹≤1 := by rw [map_inv₀,l,inv_one]
  have lim := m.jet_limit h hc ha hf ht hk true w.x.fst⁻¹ inv (inv_mul_cancel₀ nz)
  rw [p] at lim
  exact Direction.unit_excluded (w:=peakResidual A w o)
    (a:=red A w.x.fst⁻¹) u rfl (by linear_combination b/5) hn g d t s r (Or.inl lim)

theorem PeakData.regular_entries (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : A.valuation w.c.fst≤1)
    (hx : A.valuation w.x.fst≤1) :
    A.valuation (y 29).snd=1 ∧ ∀ i,
      A.valuation (FiniteLayer.entries (peakRegularRow w) (y 29).snd i)<1 := by
  let v := A.valuation
  obtain ⟨u,b,g,_,r,d,s,t⟩ := h.six_regular hc ha hf ht hk hx
  have x := h.regular_x hc ha hf ht hk hx
  have hb : v w.b.fst<1 := by rw [h.pure.2.1,map_zero];exact zero_lt_one
  have hg : v w.g.fst<1 := by rw [h.pure.2.2.2.2.1,map_zero];exact zero_lt_one
  have a : v w.u.fst<1 := Direction.small_u h.even hc ha hb d hf hg s.le x
  refine ⟨u,?_⟩
  intro i
  fin_cases i
  · exact ha
  · have h₅ : v 5=1 := by simpa using hc.integer_unit 5 (by decide)
    have ny := v.ne_zero_iff.mp (u.trans_ne one_ne_zero)
    change v (w.b.snd/(y 29).snd-2/5)<1
    rw [show w.b.snd/(y 29).snd-2/5=(5*w.b.snd-2*(y 29).snd)/(5*(y 29).snd)
      by field_simp; ring,map_div₀,map_mul v 5 (y 29).snd,h₅,u,one_mul,div_one]
    exact b
  · exact d
  · exact s
  · change v (w.g.snd/(y 29).snd)<1
    rwa [map_div₀,u,div_one]
  · exact x
  · exact t
  · exact a
  change v (w.r.snd/(y 29).snd)<1
  rwa [map_div₀,u,div_one]

#print axioms peakRegularRow
#print axioms PeakData.regular_x
#print axioms PeakData.regular_entries
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegZero (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open Polynomial
namespace JetFinite
open FiniteLayer
variable {A F K : Type} [CommRing A] [CommRing F] [Field K]
    [Algebra ℚ A] [Algebra ℚ F] [CharZero K]

def solved (u : Fin 31→K) (w : RowInput K) (t : K) : Prop :=
  let j := TrivSqZeroExt.inlHom K K
  ∀ i, FiniteLayer.family (j ∘ u) (mapInput (rat j) w) (peakBi t) i=0

theorem jet_zero (ι : A→ₐ[ℚ] K) (inj : Function.Injective ι)
    [Nontrivial A] (u : Fin 31→A) (w : RowInput A) (t : K) (ht : t≠0)
    (h : solved (ι ∘ u) (mapInput ι w) t) (i : Fin 11) :
    (rowPoly u w i).coeff 0=0 ∧ (rowPoly u w i).coeff 1=0 := by
  let j := TrivSqZeroExt.inlHom K K
  let g := finiteDualScaleMap (RingHom.id K) t
  let f := g.comp (finiteScaleJet ι.toRingHom)
  let k := j.comp ι.toRingHom
  have fc (a : A) : f (C a)=k a := by
    rw [show f (C a)=g (finiteScaleJet ι.toRingHom (C a)) from rfl,finiteScaleJet_C]
    apply TrivSqZeroExt.ext
    · rfl
    exact mul_zero _
  have fx : f X=(peakBi t) := by
    have e := finiteScaleJet_CX ι.toRingHom 1
    rw [map_one,one_mul,map_one] at e
    rw [show f X=g (finiteScaleJet ι.toRingHom X) from rfl,e]
    apply TrivSqZeroExt.ext
    · rfl
    exact mul_one _
  have q : f (rowPoly u w i)=0 := by
    rw [universal f k fc,fx]
    exact h i
  constructor
  · apply inj
    rw [map_zero]
    exact congrArg TrivSqZeroExt.fst q
  apply inj
  rw [map_zero]
  have a : t*ι ((rowPoly u w i).coeff 1)=0 := congrArg TrivSqZeroExt.snd q
  exact (mul_eq_zero.mp a).resolve_left ht

theorem jet_valid (p : A[X]) (z : A) (i : Fin 11)
    (h0 : p.coeff 0=0) (h1 : p.coeff 1=0)
    (odd : ¬evenSlot i → p.eval (-(z^3))= -p.eval (z^3)) :
    z^8 ∣ (if evenSlot i then z^2 else 1)*p.eval (z^3) := by
  let q := p.divX.divX
  have f (x : A) : p.eval x=q.eval x*x^2 := by
    have a := congrArg (Polynomial.eval x) (divX_mul_X_add p)
    have b := congrArg (Polynomial.eval x) (divX_mul_X_add p.divX)
    rw [h0,map_zero,add_zero,eval_mul,eval_X] at a
    rw [coeff_divX,h1,map_zero,add_zero,eval_mul,eval_X] at b
    rw [←a,←b,mul_assoc,←sq]
  split
  · exact ⟨q.eval (z^3),by rw [f];ring⟩
  next e =>
    have hz (x : A) : p.eval x=(q.divX.eval x*x+q.coeff 0)*x^2 := by
      have a := congrArg (Polynomial.eval x) (divX_mul_X_add q)
      rw [eval_add,eval_mul,eval_X,eval_C] at a
      rw [f,a]
    let c := algebraMap ℚ A (1/2)
    have hc : c*2=1 := by
      unfold c
      rw [←map_ofNat (algebraMap ℚ A) 2,←map_mul]
      norm_num
    have b := odd e
    rw [hz,hz] at b
    refine ⟨z*c*(q.divX.eval (z^3)+q.divX.eval (-(z^3))),?_⟩
    rw [one_mul,hz]
    linear_combination c*b-((q.divX.eval (z^3)*z^3+q.coeff 0)*(z^3)^2)*hc

theorem jet_pass [Nontrivial A] (φ : A→ₐ[ℚ] F) (ι : A→ₐ[ℚ] K)
    (inj : Function.Injective ι) (u : Fin 31→A) (w : RowInput A) (z : A)
    (hz : φ z^(7+1)=0) (t : K) (ht : t≠0)
    (h : solved (ι ∘ u) (mapInput ι w) t) :
    Fit (φ z) (NormalB.target (Direction.labels (φ ∘ u) ((φ z)^3)))
      (vary (mapInput φ w) ((φ z)^3)) := by
  intro i
  let p := rowPoly u w i
  have odd (a : ¬evenSlot i) : p.eval (-(z^3))= -p.eval (z^3) := by
    apply inj
    unfold p
    rw [specialized,specialized,map_neg,family_map,family_map,map_neg,sign_action,ite_eq_right a]
  obtain ⟨h₀,h₁⟩ := jet_zero ι inj u w t ht h i
  obtain ⟨q,hq⟩ := jet_valid p z i h₀ h₁ odd
  have a := congrArg φ hq
  unfold p at a
  rw [specialized,map_mul,apply_ite φ,map_one,map_pow,family_map,map_pow,map_mul,
    map_pow,show φ z^8=0 from hz,zero_mul] at a
  exact a

theorem jet_initial [IsDomain A] [CharZero A] {D : Type} [Field D] [CharZero D]
    (ι : A→ₐ[ℚ] K) (inj : Function.Injective ι) (ψ : A→ₐ[ℚ] D)
    (x : ℕ→A) (nx : x 0≠0) (hx : ψ (x 0)=0) (t : K) (ht : t≠0)
    (e : solved (targetWord (ι ∘ x)) (column (ι ∘ x)) t) :
    Heads (ψ ∘ x) := by
  let I : Ideal A := Ideal.span {x 0^8}
  let φ : A→ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have iff0 (a : A) : φ a=0 ↔ x 0^8 ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nil : φ (x 0)^(7+1)=0 := by
    rw [←map_pow]
    exact (iff0 _).mpr dvd_rfl
  have link : Link x φ ψ := ⟨nx,nil,hx,fun a=>(iff0 a).mp⟩
  have nz : φ 1≠0 := by
    intro v
    have s := link.leading (k:=0) (by decide) 1 (by rw [v,mul_zero])
    exact one_ne_zero ((map_one ψ).symm.trans s)
  let _ : Nontrivial (A ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have m := jet_pass φ ι inj (targetWord x) (column x) (x 0) nil t ht
    (by rw [target_map,column_map];exact e)
  rw [target_map,column_map] at m
  apply read_all link
  apply unwrap (φ ∘ x) nil
  rw [target_eq _ nil,data_eq]
  exact m

#print axioms solved
#print axioms jet_zero
#print axioms jet_valid
#print axioms jet_pass
#print axioms jet_initial
end JetFinite
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.OrderedB
local instance localPeakRegTransfer (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
namespace JetFinite
open FiniteLayer
variable {K : Type} [Field K] [CharZero K]

def atScale (m : Fin 31→K) (ρ z : K) (i : Fin 31) := (ρ/z)^weight i.val*m i

omit [CharZero K] in
theorem target_at (m : Fin 31→K) (hm : m 29=1) {ρ z : K} (hz : z≠0)
    (c : K) (u : Fin 9→K) (i : Fin 31) :
    targetWord (FiniteLayer.pack z c u (atScale m ρ z)) i=ρ^weight i.val*m i := by
  by_cases h : i.val=29
  · have e : i=29 := Fin.ext h
    subst i
    rw [targetWord,ite_eq_left rfl,hm,show weight 29=0 from rfl,pow_zero,mul_one]
  rw [targetWord,ite_eq_right h,pack_slot]
  change z^weight i.val*((ρ/z)^weight i.val*m i)=_
  rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ hz]

theorem polar_to_regular (y : Fin 31→K) (h29 : y 29≠0) (Z B ρ z : K)
    (hs : ρ^2=Z) (hz : z≠0) (c : K) (u : Fin 9→K)
    (a : K) (ha : a≠0)
    (he : a=(peakHalfLabels Z B (secondDualTargetLabels y) 29).snd) :
    let j := TrivSqZeroExt.inlHom K K
    let t := atScale (Labels.ratios y) ρ z
    Direction.labels (j ∘ targetWord (FiniteLayer.pack z c u t)) (peakBi a)=
      peakHalfLabels Z B (secondDualTargetLabels y) := by
  let m := Labels.ratios y
  let t := atScale m ρ z
  let j := TrivSqZeroExt.inlHom K K
  let o := (peakBi a)
  have hm : m 29=1 := div_self h29
  have h := peak_packet_labels y h29 Z B a ha
  dsimp only at h
  rw [←he,div_self ha,map_one] at h
  refine Eq.trans ?_ h
  funext i
  change Direction.labels (j ∘ targetWord (FiniteLayer.pack z c u t)) o i=
    Source.labels (j ∘ m) (j Z) o 1 i
  rw [Direction.labels,Source.labels,Function.comp_apply,Function.comp_apply,target_at m hm hz]
  split
  next h =>
    rw [weight,ite_eq_left h,map_mul,map_pow,←hs,map_pow,←pow_mul,
      show 2*((32-i.val)/2)=32-i.val by omega]
  next h =>
    rw [weight,ite_eq_right h,map_mul,map_pow,←hs,map_pow,←pow_mul,
      show 2*((29-i.val)/2)=29-i.val by omega,mul_one,mul_assoc]

theorem row_at (w : RowInput (DualNumber K)) (h : colors w) (r : RowInput K) (t : K)
    (e : FiniteLayer.vary r t=peakRegularRow w) :
    let j := TrivSqZeroExt.inlHom K K
    FiniteLayer.vary (mapInput (rat j) r) (peakBi t)=w := by
  let j := TrivSqZeroExt.inlHom K K
  let o := (peakBi t)
  have ev (a : K) (u : DualNumber K) (h : u.snd=0) (v : a=u.fst) :
      j a=u := TrivSqZeroExt.ext v h.symm
  have od (a : K) (u : DualNumber K) (h : u.fst=0) (v : t*a=u.snd) :
      o*j a=u := by
    apply TrivSqZeroExt.ext
    · exact (zero_mul a).trans h.symm
    change 0*0+t*a=_
    rw [zero_mul,zero_add,v]
  obtain ⟨a,b,d,f,g,x,l,v,c,s,k⟩ := h
  apply rowInput_ext
  · exact ev r.a _ a (congrArg RowInput.a e)
  · exact od r.b _ b (congrArg RowInput.b e)
  · exact ev r.d _ d (congrArg RowInput.d e)
  · exact ev r.f _ f (congrArg RowInput.f e)
  · exact od r.g _ g (congrArg RowInput.g e)
  · exact ev r.x _ x (congrArg RowInput.x e)
  · exact ev r.t _ l (congrArg RowInput.t e)
  · exact ev r.u _ v (congrArg RowInput.u e)
  · exact ev r.c _ c (congrArg RowInput.c e)
  · exact ev r.s _ s (congrArg RowInput.s e)
  · exact od r.r _ k (congrArg RowInput.r e)

#print axioms atScale
#print axioms target_at
#print axioms polar_to_regular
#print axioms row_at
end JetFinite
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakMixed (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MultiplicationBudget.OrderedB

section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    {Y : R[X]} {w : RowInput R}

theorem peak_slot_change (hy : Centered Y 32) (w : RowInput R) (c : R) (i : ℕ)
    (hi : 4 < i ∨ i=3) :
    (trial Y (chosen (peakStub w) c) (peakEntry Y w)).projected i=
      (secRsub Y (chosen w c)).coeff i := by
  change (trial Y (peakStub (chosen w c)) (peakEntry Y (chosen w c))).projected i=_
  rw [peak_trial hy,peak_projection_eq _ _ i hi]

theorem peak_reverse_change (hy : Centered Y 32) (w : RowInput R) {a : R} (ha : a*w.x=1)
    (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    (trial Y (chosen (peakStub w) 0) (peakEntry Y w)).rev a i=
      (peakDivision Y w).rev a i := by
  change (trial Y (peakStub (chosen w 0)) (peakEntry Y (chosen w 0))).rev a i=_
  rw [peak_trial hy,peak_reverse hy (chosen w 0) (e:=a) ha i (by omega),
    peak_reverse hy w ha i (by omega)]
  apply congrArg (a^3* ·)
  have e := actual_second_shift_high_slopes hy {w with u:=0}
  rcases hi with rfl|rfl|rfl
  · exact e.2.1.symm
  · exact e.2.2.1.symm
  exact e.2.2.2.symm

theorem peak_cross_high (hy : Centered Y 32) (h : rows Y w=0) (mode : Bool) (a : R)
    (ha : if mode then a*w.x=1 else a=w.x) (i : Fin 11) (hi : i.val<4) :
    piece mode Y (chosen (peakStub w) 0) a (peakEntry Y w) i=0 := by
  have k := peak_piece hy w h mode a ha i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · cases mode <;> exact k
  · cases mode <;> exact k
  · cases mode
    · rfl
    change a*w.x=1 at ha
    let d := trial Y (chosen (peakStub w) 0) (peakEntry Y w)
    change w.f*d.rev a 5-w.g*d.rev a 6=0
    rw [peak_reverse_change hy w ha 5 (by decide),peak_reverse_change hy w ha 6 (by decide)]
    exact congrFun (peak_polar_vector hy h ha) 2
  cases mode
  · rfl
  change a*w.x=1 at ha
  let d := trial Y (chosen (peakStub w) 0) (peakEntry Y w)
  change w.f*(d.rev a 3-d.k*d.rev a 5-d.l*d.rev a 6)-(d.J-d.P)*d.rev a 6=0
  rw [peak_reverse_change hy w ha 3 (by decide),peak_reverse_change hy w ha 5 (by decide),
    peak_reverse_change hy w ha 6 (by decide)]
  have e := peak_trial hy w
  have z : d.k=(peakDivision Y w).k ∧ d.l=(peakDivision Y w).l ∧ d.J=(peakDivision Y w).J := by
    rw [←e]
    exact ⟨rfl,rfl,rfl⟩
  rw [z.1,z.2.1,z.2.2]
  exact congrFun (peak_polar_vector hy h ha) 3

omit [Nontrivial R] [Algebra ℚ R] in
theorem peak_cross_scalar (c z p r s : R) (hc : z*c=1) (h : 0=p-c*r) (hs : s=p-1*r) :
    s+(z-1)*p=0 := by
  linear_combination hs-z*h+r*hc

theorem peak_crossing (hy : Centered Y 32) (h : rows Y w=0) (mode : Bool) (a z : R)
    (hz : z*w.c=1) (ha : if mode then a*w.x=1 else a=w.x) :
    ∀ i, crossing mode Y (peakStub w) a (peakEntry Y w) z i=0 := by
  rw [crossing_iff]
  refine ⟨peak_cross_high hy h mode a ha,?_⟩
  intro i hi
  have k : 4 < i ∨ i=3 := by omega
  have l := peak_projected h i hi
  rw [peak_projection_eq _ _ i k] at l
  have b := actual_original_low_c_affine hy w i k
  dsimp only at b
  rw [l] at b
  have e := actual_original_low_c_affine hy (chosen w 1) i k
  rw [peak_slot_change hy w 1 i k,peak_slot_change hy w 0 i k]
  exact peak_cross_scalar w.c z _ _ _ hz b e

end

#print axioms peak_slot_change
#print axioms peak_reverse_change
#print axioms peak_cross_high
#print axioms peak_cross_scalar
#print axioms peak_crossing
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakMixTransport (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MultiplicationBudget.OrderedB

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def peakCrossFamily (mode : Bool) (y : Fin 31→R) (w : RowInput R) (x p z b : R) (i : Fin 11) :=
  mixedFamily mode (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim x) (peakPrim p) (peakPrim z) (peakBi b) i

theorem peak_cross_jet (mode : Bool) (y : Fin 31→R) (w : RowInput R)
    (x p z b : R) (i : Fin 11) :
    peakCrossFamily mode y w x p z b i=
      mix i (peakPrim z) (peakJetFamily mode y (chosen w 0) x p b i)
        (peakJetFamily mode y (chosen w 1) x p b i) := rfl

theorem peak_cross_map [Nontrivial R] (f : R→+*S)
    (mode : Bool) (y : Fin 31→R) (w : RowInput R)
    (x p z : R) (b : S) (i : Fin 11) :
    peakCrossFamily mode (f ∘ y) (peakFwd f w) (f x) (f p) (f z) b i=
      finiteDualScaleMap f b (peakCrossFamily mode y w x p z 1 i) := by
  have h (c : R) : peakFwd f (chosen w c)=chosen (peakFwd f w) (f c) := rfl
  have e : finiteDualScaleMap f b (peakPrim z)=peakPrim (f z) := by
    apply TrivSqZeroExt.ext
    · rfl
    change b*f 0=0
    rw [map_zero,mul_zero]
  rw [peak_cross_jet,peak_cross_jet,mix_map,e,←peak_jet_transfer,
    ←peak_jet_transfer,h,h,map_zero,map_one]

end
variable {K : Type} [Field K] [CharZero K] (A : ValuationSubring K)

theorem peak_cross_reduce [Algebra ℚ A] [CharZero (ResidueField A)]
    (mode : Bool) (y : Fin 31→A) (w : RowInput A)
    (x p z : A) (b : K) (hb : b≠0)
    (sol : ∀ i, peakCrossFamily mode (A.subtype ∘ y) (peakFwd A.subtype w)
      (x:K) (p:K) (z:K) b i=0) (i : Fin 11) :
    peakCrossFamily mode (IsLocalRing.residue A ∘ y) (peakFwd (IsLocalRing.residue A) w) (IsLocalRing.residue A x)
      (IsLocalRing.residue A p) (IsLocalRing.residue A z) 1 i=0 := by
  have e := (peak_cross_map A.subtype mode y w x p z b i).symm.trans (sol i)
  let v := peakCrossFamily mode y w x p z 1 i
  have hv : v=0 := by
    apply TrivSqZeroExt.ext
    · apply Subtype.ext
      exact congrArg TrivSqZeroExt.fst e
    apply Subtype.ext
    have hr : b*A.subtype v.snd=0 := congrArg TrivSqZeroExt.snd e
    exact (mul_eq_zero.mp hr).resolve_left hb
  rw [peak_cross_map (IsLocalRing.residue A),show peakCrossFamily mode y w x p z 1 i=0 from hv,map_zero]

variable {A} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)} {o : K}

theorem PeakData.mixed_equations (h : PeakData A.valuation y w)
    (mode : Bool) (a o z : K) (ho : o≠0) (hz : z*w.c.fst=1)
    (ea : if mode then a*w.x.fst=1 else a=w.x.fst) :
    ∀ i, peakCrossFamily mode (peakJetLabels y o) (chosen (peakJetCoordinates w o) 0)
      a (peakParam y w/o) z o i=0 := by
  have hx := h.pure.2.2.2.2.2.1
  have hc := h.pure.2.2.2.2.2.2.2.2.1
  have inv (a : K) (t : DualNumber K) (ht : t.snd=0) (eq : a*t.fst=1) :
      peakPrim a*t=1 := by
    apply TrivSqZeroExt.ext
    · exact eq
    change a*t.snd+0*t.fst=0
    rw [ht,mul_zero,zero_mul,zero_add]
  have e : if mode then peakPrim a*w.x=1 else peakPrim a=w.x := by
    cases mode
    · change a=w.x.fst at ea
      subst a
      exact peak_read_even _ hx
    exact inv _ _ hx ea
  have p : peakBi o*peakPrim (peakParam y w/o)=peakEntry (NormalB.target y) w :=
    peak_read_odd o ho _ h.entry_zero
  intro i
  rw [peakCrossFamily,mixedFamily,h.jet_labels o ho,p]
  have g := peak_crossing (NormalB.target_top y) h.solve mode (peakPrim a) (peakPrim z)
    (inv _ _ hc hz) e i
  rw [←peak_vary o ho h.pure] at g
  exact g

#print axioms peakCrossFamily
#print axioms peak_cross_jet
#print axioms peak_cross_map
#print axioms peak_cross_reduce
#print axioms PeakData.mixed_equations

variable [Algebra PencilField K]
theorem PeakScale.mixed_limit (m : PeakScale A.valuation y w o)
    (h : PeakData A.valuation y w) [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : 1<A.valuation w.c.fst)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x.fst=1 else e=w.x.fst) :
    Direction.mixLimit mode (red A ((y 29).snd/o)) (chosen (peakResidual A w o) 0)
      (red A e) (red A (peakParam y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hs : A.valuation w.s.fst≤1 :=
    (h.even.low_integral hc ht (Or.inr (Or.inl hf))).1
  have ce : A.valuation w.c.fst⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hk)).mpr hk
  have cn := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hk).ne'
  let z := fun j=>liftTo A _ (m.label h j)
  let p := liftTo A _ m.p
  let a := liftTo A _ he
  let d := liftTo A _ ce.le
  let v : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ (m.bound h.b),liftTo A _ h.d,liftTo A _ h.f,
      liftTo A _ (m.bound h.g),0,liftTo A _ ht,0,0,liftTo A _ hs,liftTo A _ m.r⟩
  have ho := A.valuation.ne_zero_iff.mp (zero_lt_one.trans_le m.big).ne'
  have sol (i : Fin 11) : peakCrossFamily mode (A.subtype ∘ z) (peakFwd A.subtype v)
      (a:K) (p:K) (d:K) o i=0 := h.mixed_equations mode e o _ ho (inv_mul_cancel₀ cn) eq i
  have dd (x : K) (hx : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x hx)=red A x := (red_of (liftTo A x hx)).symm
  have hz : IsLocalRing.residue A ∘ z=Direction.single (red A ((y 29).snd/o)) := by
    rw [←m.red_labels h]
    exact funext (fun j=>dd _ (m.label h j))
  have hw : peakFwd (IsLocalRing.residue A) v=chosen (peakResidual A w o) 0 := by
    dsimp only [peakFwd,v,chosen,peakResidual]
    simp only [map_zero,dd,(red_vanish h.a).mpr ha]
  intro i
  have t := peak_cross_reduce A mode z v a p d o ho sol i
  rw [hz,hw,show IsLocalRing.residue A a=red A e from dd _ he,
    show IsLocalRing.residue A p=red A (peakParam y w/o) from dd _ m.p,
    show IsLocalRing.residue A d=0 from (dd _ ce.le).trans ((red_vanish ce.le).mpr ce)] at t
  exact t

#print axioms PeakScale.mixed_limit
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakMixOrigin (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open MultiplicationBudget.OrderedB

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.polar_entries (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a.fst<1) (hf : A.valuation w.f.fst=1)
    (ht : A.valuation w.t.fst≤1) (hk : 1<A.valuation w.c.fst) :
    A.valuation (y 29).snd=1 ∧ ∀ i,
      A.valuation (FiniteLayer.entries (peakRegularRow w) (y 29).snd i)<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  obtain ⟨o,m⟩ := peak_scale_exists v y w
  obtain ⟨hs,hr⟩ := h.even.low_integral hc ht (Or.inr (Or.inl hf))
  have s0 : red A w.s.fst=0 := (h.even.pole_rows hc ht hs hr hk).1
  have hs' : v w.s.fst<1 := (red_vanish hs).mp s0
  have un : (peakResidual A w o).f≠0 := fun z=>((red_vanish hf.le).mp z).ne hf
  have alt (hx : 1≤v w.x.fst) :
      mixLimit true (red A ((y 29).snd/o)) (chosen (peakResidual A w o) 0)
        (red A w.x.fst⁻¹) (red A (peakParam y w/o)) := by
    have nx := v.ne_zero_iff.mp (zero_lt_one.trans_le hx).ne'
    have e : v w.x.fst⁻¹≤1 := by
      rw [map_inv₀];exact (inv_le_one₀ (zero_lt_one.trans_le hx)).mpr hx
    exact m.mixed_limit h hc ha hf ht hk true _ e (inv_mul_cancel₀ nx)
  have hx : v w.x.fst≤1 := by
    by_contra! e
    have l := alt e.le
    have t : v w.x.fst⁻¹<1 := by
      rw [map_inv₀];exact (inv_lt_one₀ (zero_lt_one.trans e)).mpr e
    rw [(red_vanish t.le).mpr t] at l
    exact Direction.Polar.derivative l rfl rfl s0 un (m.live h)
  have lim := m.mixed_limit h hc ha hf ht hk false _ hx rfl
  obtain ⟨yn,b,g,p,r,d,t⟩ := Direction.Regular.derivative lim rfl rfl s0 un (m.live h)
  have x : v w.x.fst<1 := by
    by_contra! ex
    have k := alt ex
    rw [p] at k
    apply unit_excluded (w:=peakResidual A w o) (a:=red A w.x.fst⁻¹)
      yn rfl _ un g d t s0 r (Or.inr k)
    change 5*(peakResidual A w o).b=2*red A ((y 29).snd/o) at b
    linear_combination b/5
  have hs₁ : v w.d.fst<1 := (red_vanish h.d).mp d
  have ht₁ : v w.t.fst<1 := (red_vanish ht).mp t
  have hb : v w.b.fst<1 := by rw [h.pure.2.1,map_zero];exact zero_lt_one
  have hg : v w.g.fst<1 := by rw [h.pure.2.2.2.2.1,map_zero];exact zero_lt_one
  have a : v w.u.fst<1 := Direction.small_u h.even hc ha hb hs₁ hf hg hs x
  obtain ⟨hy,ho⟩ := m.at_unit _ h.second yn
  refine ⟨hy,?_⟩
  intro i
  fin_cases i
  · exact ha
  · have five : reads A (5:K) 5 := by
      have l := read_scalar (5:A)
      change reads A (A.subtype 5) (IsLocalRing.residue A 5) at l
      rw [map_ofNat,map_ofNat] at l
      exact l
    have e := (five.mul (reads.of_le (m.bound h.b))).sub (reads.of_le (m.bound h.second)).twice
    change 5*red A (w.b.snd/o)=2*red A ((y 29).snd/o) at b
    rw [b,sub_self] at e
    have n := (red_vanish e.1).mp e.2
    have h₅ : v 5=1 := by simpa using hc.integer_unit 5 (by decide)
    have ny := v.ne_zero_iff.mp (hy.trans_ne one_ne_zero)
    have no := v.ne_zero_iff.mp (ho.trans_ne one_ne_zero)
    change v (w.b.snd/(y 29).snd-2/5)<1
    rw [show w.b.snd/(y 29).snd-2/5=
      (5*(w.b.snd/o)-2*((y 29).snd/o))/(5*((y 29).snd/o)) by field_simp; ring,
      map_div₀,map_mul v 5 ((y 29).snd/o),h₅,one_mul,map_div₀ v (y 29).snd o,
      hy,ho,div_one,div_one]
    exact n
  · exact hs₁
  · exact hs'
  · change v (w.g.snd/(y 29).snd)<1
    rw [map_div₀,hy,div_one]
    exact peak_descent (m.bound h.g) ho g
  · exact x
  · exact ht₁
  · exact a
  change v (w.r.snd/(y 29).snd)<1
  rw [map_div₀,hy,div_one]
  exact peak_descent m.r ho r

#print axioms PeakData.polar_entries
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
