import FirstPeakSixRead
import FirstPeakSixMixedActual

/-! The first odd direction over the same residue field, without an integrality condition on the original u. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
local instance dualRat (E : Type) [Field E] [CharZero E] :
    Algebra ℚ (DualNumber E) := secondDualRatAlgebra _

def dirInput {E : Type} [Field E] [CharZero E] (w : RowInput E) :=
  mapInput (rat (algebraMap E (DualNumber E))) w

def limit {E : Type} [Field E] [CharZero E] (mode : Bool) (u : E) (w : RowInput E)
    (a p : E) :=
  let j := algebraMap E (DualNumber E)
  ∀ i, family mode (j ∘ single u) (dirInput w) (j a) (j p) (DualNumber.eps : DualNumber E) i=0

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Scale A.valuation Y w o) (h : Model A.valuation Y w)

def vertex (A : ValuationSubring K) (w : RowInput K) (o : K) : RowInput (ResidueField A) :=
  ⟨0,red A (w.b/o),red A w.d,red A w.f,red A (w.g/o),0,red A w.t,0,
    red A w.c,red A w.s,red A (w.r/o)⟩

include m h in
theorem lift_limit [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1) (ht : A.valuation w.t≤1)
    (hs : A.valuation w.s≤1) (hr : A.valuation w.c≤1)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x=1 else e=w.x) :
    limit mode (red A (Y.coeff 29/o)) (vertex A w o) (red A e) (red A (entry Y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,b,g,p,r⟩ := sizes m
  let z := liftTo A o m.small.le
  let a := liftTo A e he
  let u := liftTo A (entry Y w/o) p
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ g,0,liftTo A w.t ht,0,liftTo A w.c hr,liftTo A w.s hs,liftTo A _ r⟩
  have up : vary (mapInput (rat A.subtype) v) (z:K)=stub w w.t w.c w.s w.r := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,w.t,0,w.c,w.s,o*(w.r/o)⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz]
    rfl
  have un : z≠0 := fun k => m.nz (congrArg (fun t : A => (t:K)) k)
  have nz : w.f≠0 := A.valuation.ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  have sol (i : Fin 11) : family mode (A.subtype ∘ lifted h m)
      (mapInput (rat A.subtype) v) (a:K) (u:K) (z:K) i=0 := by
    rw [family,show NormalB.target (labels (A.subtype ∘ lifted h m) (z:K))=Y from
      lifted_up m h,up,show (z:K)*(u:K)=entry Y w from mul_div_cancel₀ _ m.nz]
    exact actual h nz mode e eq i
  let j := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  have dd (k : K) (q : A.valuation k≤1) : toDual A (liftTo A k q)=j (red A k) :=
    congrArg j (red_of (liftTo A k q)).symm
  have down : mapInput (rat (toDual A)) v=dirInput (vertex A w o) := by
    change (⟨toDual A (liftTo A w.a h.a),toDual A (liftTo A _ b),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      toDual A (liftTo A _ g),toDual A 0,toDual A (liftTo A w.t ht),toDual A 0,
      toDual A (liftTo A w.c hr),toDual A (liftTo A w.s hs),toDual A (liftTo A _ r)⟩ :
        RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,(red_vanish h.a).mpr ha,map_zero]
    change _=mapInput (rat j) (vertex A w o)
    simp only [mapInput,vertex,map_zero]
    rfl
  have y : toDual A ∘ lifted h m=j ∘ single (red A (Y.coeff 29/o)) := by
    rw [←lifted_down m h]
    rfl
  dsimp only [limit]
  intro i
  have f := collapse mode _ _ a u z un m.small sol i
  rw [y,down,show toDual A a=j (red A e) from dd _ he,
    show toDual A u=j (red A (entry Y w/o)) from dd _ p] at f
  exact f

#print axioms lift_limit
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Homogenize only the seven raw remainder rows. The sign reversal of the odd labels fixes the reciprocal constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R S : Type} [CommRing R] [CommRing S]

theorem mix_map (φ : R →+* S) (i : Fin 11) (z t u : R) :
    φ (mix i z t u)=mix i (φ z) (φ t) (φ u) := by
  unfold mix
  split <;> simp only [map_add,map_mul,map_sub,map_one]

theorem mix_mul (i : Fin 11) (z t u k : R) :
    mix i z (k*t) (k*u)=k*mix i z t u := by unfold mix;split <;> ring

variable [Algebra ℚ R] [Algebra ℚ S]
    (mode : Bool) (u : Fin 31 → R) (w : RowInput R) (a p z : R)

def mixedFamily (o : R) (i : Fin 11) :=
  crossing mode (NormalB.target (labels u o)) (vary w o) a (o*p) z i

def mixPoly (i : Fin 11) : R[X] :=
  mix i (C z) (liftFamily mode u (chosen w 0) a p i)
    (liftFamily mode u (chosen w 1) a p i)

theorem chosen_map (φ : R →ₐ[ℚ] S) (c : R) :
    mapInput φ (chosen w c)=chosen (mapInput φ w) (φ c) := rfl

theorem mix_universal [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (h : ∀ t, φ (C t)=ψ t) (i : Fin 11) :
    φ (mixPoly mode u w a p z i)=mixedFamily mode (ψ ∘ u) (mapInput (rat ψ) w)
      (ψ a) (ψ p) (ψ z) (φ X) i := by
  rw [mixPoly,mix_map,h,universal mode u _ a p φ ψ h,universal mode u _ a p φ ψ h,
    chosen_map,chosen_map,map_zero,map_one]
  rfl

variable {K : Type} [Field K] [CharZero K]

theorem mix_signed (v : Fin 31 → K) (y : RowInput K) (b q r o : K) (i : Fin 11) :
    mixedFamily mode v y b q r (-o) i=
      sign i*mixedFamily mode v y b q r o i := by
  have s (k : K) := signed mode v (chosen y k) b q o i
  exact (congrArg₂ (mix i r) (s 0) (s 1)).trans (mix_mul i r _ _ _)

variable {A : ValuationSubring K} [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

theorem mix_collapse (v : Fin 31 → A) (y : RowInput A) (b q r o : A)
    (hn : o≠0) (ho : A.valuation o<1)
    (f : ∀ i, mixedFamily mode (A.subtype ∘ v) (mapInput (rat A.subtype) y)
      (b:K) (q:K) (r:K) (o:K) i=0) (i : Fin 11) :
    mixedFamily mode (toDual A ∘ v) (mapInput (rat (toDual A)) y) (toDual A b)
      (toDual A q) (toDual A r) (DualNumber.eps : DualNumber (ResidueField A)) i=0 := by
  let F := mixPoly mode v y b q r i
  have ev (t : A) :
      A.subtype (F.eval t)=mixedFamily mode (A.subtype ∘ v) (mapInput (rat A.subtype) y)
        (b:K) (q:K) (r:K) (t:K) i := by
    let φ := A.subtype.comp (evalRingHom t)
    have g := mix_universal mode v y b q r φ A.subtype (fun _ => congrArg A.subtype eval_C) i
    rw [show φ X=(t:K) from congrArg A.subtype eval_X] at g
    exact g
  have pos : F.eval o=0 := by
    apply Subtype.ext
    exact (ev o).trans (f i)
  have neg : F.eval (-o)=0 := by
    apply Subtype.ext
    have t := ev (-o)
    change _=mixedFamily mode (A.subtype ∘ v) (mapInput (rat A.subtype) y)
      (b:K) (q:K) (r:K) (-(o:K)) i at t
    rw [mix_signed,f,mul_zero] at t
    exact t
  have k : residue A o=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact ho
  have g := opposite (residue A) F o hn k pos neg
  unfold F at g
  rw [mix_universal mode v y b q r (jet (residue A)) (toDual A) (jet_const _),jet_X] at g
  exact g

#print axioms mix_universal
#print axioms mix_signed
#print axioms mix_collapse
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! A reciprocal constant gives a mixed square-zero direction in the original residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
local instance mixDualRat (E : Type) [Field E] [CharZero E] :
    Algebra ℚ (DualNumber E) := secondDualRatAlgebra _

def mixLimit {E : Type} [Field E] [CharZero E] (mode : Bool) (u : E) (w : RowInput E)
    (a p : E) :=
  let j := algebraMap E (DualNumber E)
  ∀ i, mixedFamily mode (j ∘ single u) (dirInput w) (j a) (j p) 0 (DualNumber.eps : DualNumber E) i=0

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Scale A.valuation Y w o) (h : Model A.valuation Y w)

include m h in
theorem mix_lift [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hf : A.valuation w.f=1) (ht : A.valuation w.t≤1)
    (hs : A.valuation w.s≤1) (hr : 1<A.valuation w.c)
    (mode : Bool) (e : K) (he : A.valuation e≤1)
    (eq : if mode then e*w.x=1 else e=w.x) :
    mixLimit mode (red A (Y.coeff 29/o)) (chosen (vertex A w o) 0) (red A e) (red A (entry Y w/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,b,g,p,r⟩ := sizes m
  have hi : A.valuation w.c⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr
  have cn := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hr).ne'
  let q := liftTo A w.c⁻¹ hi.le
  let z := liftTo A o m.small.le
  let a := liftTo A e he
  let u := liftTo A (entry Y w/o) p
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ g,0,liftTo A w.t ht,0,0,liftTo A w.s hs,liftTo A _ r⟩
  have up : vary (mapInput (rat A.subtype) v) (z:K)=stub w w.t 0 w.s w.r := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,w.t,0,0,w.s,o*(w.r/o)⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz]
    rfl
  have un : z≠0 := fun k => m.nz (congrArg (fun t : A => (t:K)) k)
  have nz : w.f≠0 := A.valuation.ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  have sol (i : Fin 11) : mixedFamily mode (A.subtype ∘ lifted h m)
      (mapInput (rat A.subtype) v) (a:K) (u:K) (q:K) (z:K) i=0 := by
    rw [mixedFamily,show NormalB.target (labels (A.subtype ∘ lifted h m) (z:K))=Y from
      lifted_up m h,up,show (z:K)*(u:K)=entry Y w from mul_div_cancel₀ _ m.nz]
    exact cross_actual h nz mode e w.c⁻¹ (inv_mul_cancel₀ cn) eq i
  let j := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  have dd (k : K) (q : A.valuation k≤1) : toDual A (liftTo A k q)=j (red A k) :=
    congrArg j (red_of (liftTo A k q)).symm
  have down : mapInput (rat (toDual A)) v=dirInput (chosen (vertex A w o) 0) := by
    change (⟨toDual A (liftTo A w.a h.a),toDual A (liftTo A _ b),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      toDual A (liftTo A _ g),toDual A 0,toDual A (liftTo A w.t ht),toDual A 0,
      toDual A (0),toDual A (liftTo A w.s hs),toDual A (liftTo A _ r)⟩ :
        RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,(red_vanish h.a).mpr ha,map_zero]
    change _=mapInput (rat j) (chosen (vertex A w o) 0)
    simp only [mapInput,chosen,vertex,map_zero]
    rfl
  have y : toDual A ∘ lifted h m=j ∘ single (red A (Y.coeff 29/o)) := by
    rw [←lifted_down m h]
    rfl
  dsimp only [mixLimit]
  intro i
  have f := mix_collapse mode _ _ a u q z un m.small sol i
  rw [y,down,show toDual A a=j (red A e) from dd _ he,
    show toDual A u=j (red A (entry Y w/o)) from dd _ p,
    show toDual A q=0 from (dd _ hi.le).trans (by rw [(red_vanish hi.le).mpr hi,map_zero])] at f
  exact f

#print axioms mix_lift
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
