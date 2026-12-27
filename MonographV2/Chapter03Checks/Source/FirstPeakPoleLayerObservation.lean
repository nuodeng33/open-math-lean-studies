import FirstPeakPoleLayerConstraints
import FirstPeakSixFamily
import FirstPeakPoleLayerProject
import FirstPeakPoleLayerMiddle

/-! The signed pair is obtained by applying the physical dilation to the original model. In particular c itself is fixed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
open Dilation
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ}

theorem reflected {Y : K[X]} {w : RowInput K} (h : Model ν Y w) :
    Model ν (scale (-1) 32 Y) (dilate (-1) w) := by
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have e (j : ℕ) (a : K) : ν ((-1)^j*a)=ν a := by
    rw [map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul]
  refine ⟨Dilation.centered n h.center (by decide),?_,(e 2 _).trans_le h.a,
    (e 3 _).trans_le h.b,(e 4 _).trans_le h.d,(e 6 _).trans_le h.f,
    (e 7 _).trans_le h.g,rows_dilate n h.center w h.solve⟩
  intro j
  rw [exact_slot n 32 j.val (by omega),e]
  exact h.small j

def full (v : ℕ → K) (c : K) : RowInput K := {data v with c:=c}

theorem coordinates (v : ℕ → K) (c : K) :
    full v c=
    ⟨v 0^2*v 1+1/3*(2*(v 0^2*v 11)-v 0^2*v 12),
      v 0^3*v 16*(v 0^3*v 2+2/5),v 0*v 3,1,v 0^3*v 16*(v 0^4*v 5),v 0*v 6,
      v 0^2*v 7+1/18*(2*(v 0^2*v 11)-v 0^2*v 12),
      v 0^2*v 8+1/9*(2*(v 0^2*v 11)-v 0^2*v 12),
      c,v 0*v 4,v 0^3*v 16*(v 0^2*v 10)⟩ := by
  simp only [full,data,a,b,g,s,r,t,u,x,W29,shift,Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,
    sym_eq v 0 2 (by decide) (by decide),
    sym_eq v 1 3 (by decide) (by decide),
    sym_eq v 2 1 (by decide) (by decide),
    sym_eq v 3 1 (by decide) (by decide),
    sym_eq v 4 4 (by decide) (by decide),
    sym_eq v 5 1 (by decide) (by decide),
    sym_eq v 6 2 (by decide) (by decide),
    sym_eq v 7 2 (by decide) (by decide),
    sym_eq v 9 2 (by decide) (by decide),
    sym_eq v 10 2 (by decide) (by decide),
    sym_eq v 11 2 (by decide) (by decide),
    sym_eq v 15 3 (by decide) (by decide)]
  norm_num

omit [CharZero K] in
theorem labels_reflect (v : ℕ → K) :
    NormalB.target (labels (plug v (-v 16)))=scale (-1) 32 (NormalB.target (labels v)) := by
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have t := Dilation.centered n (NormalB.target_top (labels v)) (by decide)
  rw [←NormalB.centered_series t]
  apply congrArg NormalB.target
  funext j
  rw [OrderedB.values,exact_slot n 32 j.val (by omega),Source.coefficients]
  by_cases a : j.val=29
  · norm_num [labels,plug,a]
  have e : targetIndex j.val≠16 := by unfold targetIndex;split_ifs <;> omega
  by_cases b : j.val%2=0
  · rw [show 32-j.val=2*((32-j.val)/2) by omega,pow_mul]
    simp [labels,plug,a,b,e]
  rw [show 32-j.val=1+2*((31-j.val)/2) by omega,pow_add,pow_mul]
  simp [labels,plug,a,b,e]

theorem as_constraints {v : ℕ → K} {c : K}
    (m : Model ν (NormalB.target (labels v)) (full v c)) : regularInput v c := by
  have q := PolarLayer.all m (show (full v c).f=1 from rfl)
  have e : (full v c).x=v 0*v 6 := by rw [coordinates]
  have s0 : (full v c).s=v 0*v 4 := by rw [coordinates]
  have r0 : (full v c).r=v 0^3*v 16*(v 0^2*v 10) := by rw [coordinates]
  rw [e,s0,r0] at q
  exact q

theorem both {v : ℕ → K} {c : K}
    (m : Model ν (NormalB.target (labels v)) (full v c)) :
    regularInput v c ∧ regularInput (plug v (-v 16)) c := by
  have e : dilate (-1) (full v c)=full (plug v (-v 16)) c := by
    rw [coordinates,coordinates]
    norm_num [dilate,plug]
  have q := reflected m
  rw [←labels_reflect,e] at q
  exact ⟨as_constraints m,as_constraints q⟩

#print axioms reflected
#print axioms coordinates
#print axioms labels_reflect
#print axioms both
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! Specialization of the full signed pair, with exact bounds and common initial conditions separated from the three endpoint ranks. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
open PolarLayer.Calc Polynomial OrderedB BRowBridge
variable {A K F Γ : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [Field K] [CharZero K]
    [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]

structure Witness (ι : A →ₐ[ℚ] K) (ψ : A →ₐ[ℚ] F) (ν : Valuation K Γ)
    (s t : Side) (u v : A) (w : ℕ → A) (c : K) : Prop where
  inj : Function.Injective ι
  a : ι u≠0
  b : ι v≠0
  eta : ι (w 16)≠0
  unit : w 0=1
  small : ψ u=0
  inverse : ∃ g : A, ι g*c=1 ∧ ψ g=0
  rows : let y := ι ∘ launch s t u v w
         Model ν (NormalB.target (labels y)) (full y c)

omit [IsDomain A] in
theorem advanced (ι : A →ₐ[ℚ] K) (s t : Side) (u v : A) (w : ℕ → A) :
    ι ∘ launch s t u v w=advance (degree s) (degree t) (ι u) (ι v) (ι ∘ w) := by
  funext j
  simp [launch,advance]

variable {ι : A →ₐ[ℚ] K} {ψ : A →ₐ[ℚ] F} {s t : Side} {ν : Valuation K Γ}
    {u v : A} {w : ℕ → A} {c : K}

theorem Witness.observe (h : Witness ι ψ ν s t u v w c) (q : Bool) (hv : Place ψ q v) :
    ∃ (z : Fin 16 → A) (g : A),
      Reduction ι.toRingHom ψ.toRingHom w c g ∧
      Chart s t (ι u) (ι v) c (ι ∘ w) (ι ∘ z) ∧ Base (ψ ∘ w) (ψ ∘ z) ∧
      ∀ i, ψ (z i)=value (ψ ∘ w) (filter s t q i) := by
  have nu : ι (launch s t u v w 0)≠0 := by rw [start _ _ _ _ _ h.unit,map_mul];exact mul_ne_zero h.a h.b
  have nw : ι (launch s t u v w 16)≠0 := by
    have e (k : Side) : degree k 16=0 := by cases k <;> rfl
    rw [launch,advance,e,e,pow_zero,pow_zero,one_mul,one_mul]
    exact h.eta
  obtain ⟨p,n⟩ := PolarLayer.Calc.both h.rows
  obtain ⟨z,r,m⟩ := response s t u v w ψ q h.small hv h.unit ι c nu nw p n
  rw [advanced] at m
  have chart : Chart s t (ι u) (ι v) c (ι ∘ w) (ι ∘ z) :=
    normalized h.a h.b (by rw [Function.comp_apply,h.unit,map_one]) m
  obtain ⟨g,b,l⟩ := h.inverse
  have j : Reduction ι.toRingHom ψ.toRingHom w c g := ⟨h.inj,h.unit,b,l⟩
  exact ⟨z,g,j,chart,reduce_base _ _ j chart,r⟩

theorem outer_result (h : Witness ι ψ ν .outer .outer u 1 w c) : allZero (ψ ∘ w) := by
  obtain ⟨z,_,r,a,_,e⟩ := h.observe false (map_one ψ)
  exact eliminate _ _ (reduce_outer _ _ r a) e

theorem first_band (h : Witness ι ψ ν .meeting .outer u v w c) (q : Bool)
    (hv : Place ψ q v) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    vanishing (ψ ∘ w) ∧ (q=true → ψ (w 2)=0) := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe q hv
  have k : Center (ψ ∘ w) (ψ ∘ z) := by
    cases q
    · exact joint_read _ _ m.one e
    exact higher_read _ _ m.one e
  have n := index_nonzero _ _ k.toCommon m.q0 l
  obtain ⟨b,d⟩ := reduce_higher _ _ r h.small a n
  have y := central_zero _ _ k m b d
  refine ⟨y,?_⟩
  intro f
  subst q
  exact higher_b _ _ y m e

theorem second_band (h : Witness ι ψ ν .inner .meeting u v w c)
    (hv : ψ v=0) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    vanishing (ψ ∘ w) := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe true hv
  have k : Center (ψ ∘ w) (ψ ∘ z) := lower_read _ _ m.one e
  have n := index_nonzero _ _ k.toCommon m.q0 l
  obtain ⟨b,d,_⟩ := reduce_lower _ _ r h.small a n
  change ψ v^4*ψ (z 8)*ψ (z 13)-ψ (z 9)*ψ (z 12)=0 at d
  rw [hv,zero_pow (by decide),zero_mul,zero_mul,zero_sub,neg_eq_zero] at d
  exact central_zero _ _ k m ((mul_eq_zero.mp d).resolve_left n) b

theorem final_band (h : Witness ι ψ ν .inner .meeting u 1 w c)
    (eta : ψ (w 16)=0) (l : linearForm (ψ (w 11)) (ψ (w 12)) (ψ (w 13)) (ψ (w 14))≠0) :
    relation (ψ ∘ w)=0 := by
  obtain ⟨z,_,r,a,m,e⟩ := h.observe false (map_one ψ)
  have k : Common (ψ ∘ w) (ψ ∘ z) := last_read _ _ m.one e
  have n := index_nonzero _ _ k m.q0 l
  obtain ⟨b,d,p⟩ := reduce_lower _ _ r h.small a n
  change ψ 1^4*ψ (z 8)*ψ (z 13)-ψ (z 9)*ψ (z 12)=0 at d
  change ψ 1^4*ψ (z 10)*ψ (z 13)-ψ (z 9)*ψ (z 14)=0 at p
  rw [map_one,one_pow,one_mul] at d p
  exact terminal _ (z:=ψ ∘ z) ⟨m.one,m.shift,m.linear,eta,m.q0,m.q2,m.q3,b,d,p,e⟩

#print axioms Witness.observe
#print axioms outer_result
#print axioms first_band
#print axioms second_band
#print axioms final_band
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
