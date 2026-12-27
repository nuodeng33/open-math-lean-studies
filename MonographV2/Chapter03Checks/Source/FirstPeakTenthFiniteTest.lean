import FirstPeakTenthLift
import FirstPeakCompact
import FirstPeakTenthOrder
import FirstPeakTenthBounded

/-! The complete eleven equations pass to a square-zero first-order test with the measured odd coefficients. No row is discarded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {R S : Type} [CommRing R] [CommRing S]
def twist (w : RowInput R) (z : R) : RowInput R :=
  ⟨w.a,z*w.b,w.d,w.f,z*w.g,w.x,w.t,w.u,w.c,w.s,z*w.r⟩

theorem twist_map [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (w : RowInput R) (z : R) :
    mapInput φ (twist w z)=twist (mapInput φ w) (φ z) := by simp [twist,mapInput]

def system [Algebra ℚ R] (y : Fin 31 → R) (w : RowInput R) (z : R) :=
  rows (NormalB.target (labels y z)) (twist w z)

variable [Algebra ℚ R] [Algebra ℚ S]

theorem system_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R)
    (w : RowInput R) (z : R) :
    φ ∘ system y w z=system (φ ∘ y) (mapInput φ w) (φ z) := by
  have h := rows_map φ (NormalB.target_top (labels y z)) (twist w z)
  rw [labels_map,twist_map] at h
  exact h

def familyPoly (y : Fin 31 → R) (w : RowInput R) : Fin 11 → R[X] :=
  system (C ∘ y) (mapInput (rat C) w) X

theorem specialize [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (e : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R) (i : Fin 11) :
    φ (familyPoly y w i)=system (ψ ∘ y) (mapInput (rat ψ) w) (φ X) i := by
  let f := rat φ
  have a : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,e]
  have b : f ∘ (C ∘ y)=ψ ∘ y := funext fun i => e (y i)
  have z := system_map f (C ∘ y) (mapInput (rat C) w) X
  rw [a,b] at z
  exact congrFun z i

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Witness (u : K) (w : RowInput K) :=
  let φ := algebraMap K (DualNumber K)
  system (φ ∘ single u) (mapInput (rat φ) w) (DualNumber.eps : DualNumber K)=0

theorem negate (y : Fin 31 → K) (w : RowInput K) (z : K) (h : system y w z=0) :
    system y w (-z)=0 := by
  have eq := rows_dilate (show (-1:K)≠0 from neg_ne_zero.mpr one_ne_zero)
    (NormalB.target_top (labels y z)) (twist w z) h
  have e : dilate (-1) (twist w z)=twist w (-z) := by norm_num [dilate,twist]
  rw [e,opposite_target] at eq
  exact eq

theorem jet_witness [Algebra ℚ A] [CharZero (ResidueField A)] (y : Fin 31 → A)
    (w : RowInput A) (z : A) (nz : z≠0) (hz : residue A z=0)
    (u : ResidueField A) (eq : residue A ∘ y=single u)
    (sol : system (A.subtype ∘ y) (mapInput (rat A.subtype) w) (z:K)=0) :
    Witness u (mapInput (rat (residue A)) w) := by
  let φ := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  let _ : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _
  have v : mapInput (rat (toDual A)) w=mapInput (rat φ) (mapInput (rat (residue A)) w) := rfl
  have j : toDual A ∘ y=φ ∘ single u := by rw [←eq];rfl
  unfold Witness
  funext i
  have ev (t : A) :
      A.subtype ((familyPoly y w i).eval t)=system (A.subtype ∘ y)
        (mapInput (rat A.subtype) w) (t:K) i := by
    let f := A.subtype.comp (evalRingHom t)
    have q := specialize f A.subtype (fun _ => congrArg A.subtype eval_C) y w i
    rw [show f X=(t:K) from congrArg A.subtype eval_X] at q
    exact q

  have pos : (familyPoly y w i).eval z=0 := by
    apply Subtype.ext
    exact (ev z).trans (congrFun sol i)
  have neg : (familyPoly y w i).eval (-z)=0 := by
    apply Subtype.ext
    exact (ev (-z)).trans (congrFun (negate _ _ _ sol) i)
  have result := opposite (residue A) _ z nz hz pos neg
  rw [specialize (jet (residue A)) (toDual A) (jet_const _) y w i,Direction.jet_X,j,v] at result
  exact result

def pack (A : ValuationSubring K) (w : RowInput K) (o : K) : RowInput (ResidueField A) :=
  ⟨red A w.a,red A (w.b/o),red A w.d,red A w.f,red A (w.g/o),red A w.x,
    red A w.t,red A w.u,red A w.c,red A w.s,red A (w.r/o)⟩

theorem matrix_test [Algebra PencilField K] [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (compact : Compact A.valuation w) (r : A.valuation w.r≤A.valuation o) :
    Witness (red A (Y.coeff 29/o)) (pack A w o) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,b,g,_⟩ := sizes m
  obtain ⟨_,_,_,_,_,x,t,u,c,s,_⟩ := (compact_iff _ _).mp compact
  have low : A.valuation (w.r/o)≤1 := by
    rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr m.nz)]
    exact r
  let z := liftTo A o m.small.le
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,liftTo A _ g,
      liftTo A _ x,liftTo A _ t,liftTo A _ u,liftTo A _ c,liftTo A _ s,liftTo A _ low⟩
  have up : twist (mapInput (rat A.subtype) v) (z:K)=w := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),w.x,w.t,w.u,w.c,w.s,o*(w.r/o)⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz]
  have down : mapInput (rat (residue A)) v=pack A w o := by
    have e (k : K) (a : A.valuation k≤1) : rat (residue A) (liftTo A k a)=red A k :=
      (red_of (liftTo A k a)).symm
    simp only [pack,mapInput,v,e]
  have zn : z≠0 := fun e => m.nz (congrArg (fun t : A => (t:K)) e)
  have zero : residue A z=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact m.small
  rw [←down]
  apply jet_witness (lifted h m) v z zn zero _ (lifted_down m h)
  rw [system,up,show (z:K)=o from rfl,lifted_up m h]
  exact h.solve

#print axioms system_map
#print axioms jet_witness
#print axioms matrix_test
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At the tenth unit a maximal odd denominator can be taken in degree three over the original source. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {F E : Type} [Field F] [Field E]

def extension (φ : F →+* E) : DualNumber F →+* DualNumber E where
  toFun z := ⟨φ z.fst,φ z.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_mul' u v := by
    ext
    · change φ (u.fst*v.fst)=φ u.fst*φ v.fst
      rw [map_mul]
    change φ (u.fst*v.snd+u.snd*v.fst)=φ u.fst*φ v.snd+φ u.snd*φ v.fst
    rw [map_add,map_mul,map_mul]

theorem extension_injective (φ : F →+* E) : Function.Injective (extension φ) := by
  intro x y h
  ext
  · exact φ.injective (congrArg (fun z : DualNumber E => z.fst) h)
  exact φ.injective (congrArg (fun z : DualNumber E => z.snd) h)

variable [CharZero F] [CharZero E]
local instance extRat (D : Type) [Field D] [CharZero D] :
    Algebra ℚ (DualNumber D) := secondDualRatAlgebra _

theorem pullback (φ : F →+* E) (u : F) (w : RowInput F)
    (h : Witness (φ u) (mapInput (rat φ) w)) : Witness u w := by
  let j := algebraMap F (DualNumber F)
  let k := algebraMap E (DualNumber E)
  let ψ := rat (extension φ)
  have e (x : F) : ψ (j x)=k (φ x) := by
    change (⟨φ x,φ 0⟩ : DualNumber E)=⟨φ x,0⟩
    rw [map_zero]
  have t : ψ (DualNumber.eps : DualNumber F)=DualNumber.eps := by
    change (⟨φ 0,φ 1⟩ : DualNumber E)=⟨0,1⟩
    rw [map_zero,map_one]
  have x : mapInput ψ (mapInput (rat j) w)=mapInput (rat k) (mapInput (rat φ) w) := by
    apply vec_inj
    rw [natural_vec,natural_vec,natural_vec,natural_vec]
    funext i
    exact e _
  have y : ψ ∘ (j ∘ single u)=k ∘ single (φ u) := by
    funext i
    simp only [Function.comp_apply,e]
    by_cases a : i.val=29 <;> simp [single,a]
  have b := system_map ψ (j ∘ single u) (mapInput (rat j) w) (DualNumber.eps : DualNumber F)
  change system (k ∘ single (φ u)) (mapInput (rat k) (mapInput (rat φ) w))
    (DualNumber.eps : DualNumber E)=0 at h
  rw [t,x,y,h] at b
  unfold Witness
  funext i
  apply extension_injective φ
  change ψ (system (j ∘ single u) (mapInput (rat j) w) DualNumber.eps i)=ψ 0
  rw [map_zero]
  exact congrFun b i

#print axioms extension_injective
#print axioms pullback
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)

include h in
theorem label_image : ∃ p : PencilSource,
    (targetAt (original K σ) ρ).coeff 29=ρ^3*σ p := by
  let p := targetPolynomials dst₁ 29
  refine ⟨baseEmbedding familyOne familyOne_injective p,?_⟩
  rw [show (targetAt (original K σ) ρ).coeff 29=ρ^3*target K dst₁ 29 from h.coefficient 29,
    GeometricMass.target_eq,Function.comp_apply,on_base K familyOne familyOne_injective]
  rfl

include a in
theorem divide_grade (i : Fin 11) (n : ℕ) (hn : ∃ k, degree i=2*k+n) :
    ∃ t : PencilSource, FreeRows.vec (inputAt (original K σ) ρ) i=ρ^n*σ t := by
  obtain ⟨k,e⟩ := hn
  have j : ρ^2*σ (coordinate 0)=1 := (source_grade σ ρ 0).symm.trans a
  refine ⟨(coordinate 0)⁻¹^k*coordinate i,?_⟩
  rw [source_grade σ ρ i,e,pow_add,pow_mul,map_mul,map_pow,map_inv₀,inv_eq_of_mul_eq_one_left j]
  change (ρ^2)^k*ρ^n*σ (coordinate i)=_
  ring

include hc h a in
theorem origin (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1) :
    ∃ p : PencilSource, Active A (targetAt (original K σ) ρ) (inputAt (original K σ) ρ)
      (ρ^3*σ p) := by
  let Y := targetAt (original K σ) ρ
  let w := inputAt (original K σ) ρ
  let v := A.valuation
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := choose h hc b g
  have u : v o=max (v (Y.coeff 29)) (max (v w.b) (v w.g)) := (pivot m (h.model hc) hc).1
  have splitMax (x y : K) : max (v x) (v y)=v x ∨ max (v x) (v y)=v y :=
    (le_total (v y) (v x)).imp max_eq_left max_eq_right
  have e : ∃ p : PencilSource, v (ρ^3*σ p)=v o := by
    rcases le_total (max (v w.b) (v w.g)) (v (Y.coeff 29)) with y|y
    · obtain ⟨p,k⟩ := label_image h
      exact ⟨p,(congrArg v k.symm).trans (u.trans (max_eq_left y)).symm⟩
    have y := max_eq_right y
    rcases splitMax w.b w.g with l|l
    · obtain ⟨p,k⟩ := divide_grade a 1 3 ⟨0,rfl⟩
      exact ⟨p,(congrArg v k.symm).trans (u.trans (y.trans l)).symm⟩
    obtain ⟨p,k⟩ := divide_grade a 4 3 ⟨2,rfl⟩
    exact ⟨p,(congrArg v k.symm).trans (u.trans (y.trans l)).symm⟩
  obtain ⟨p,d⟩ := e
  exact ⟨p,v.pos_iff.mp ((v.pos_iff.mpr m.nz).trans_eq d.symm),
    d.trans_lt m.small,d.trans m.largest,fun i j k => (m.lower i j k).trans_eq d.symm⟩

#print axioms label_image
#print axioms divide_grade
#print axioms origin
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Necessary finite matrix test in the odd residue field of the original prime. Every even and divided odd coordinate is read before transport. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)

include hs a in
theorem even_capture (i : Fin 11) (d : ∃ k, degree i=2*k+0)
    (e : A.valuation (FreeRows.vec (inputAt (original K σ) ρ) i)≤1) :
    ∃ t, restrictResidue hs t=red A (FreeRows.vec (inputAt (original K σ) ρ) i) := by
  obtain ⟨k,r⟩ := divide_grade a i 0 d
  rw [pow_zero,one_mul] at r
  rw [r] at e ⊢
  exact captures hs k e

include hs h in
theorem odd_capture (p x : PencilSource) (k : K) (eq : k=ρ^3*σ x)
    (e : A.valuation k≤A.valuation (ρ^3*σ p)) (n : ρ^3*σ p≠0) :
    ∃ t, restrictResidue hs t=red A (k/(ρ^3*σ p)) := by
  have v : A.valuation (k/(ρ^3*σ p))≤1 := by
    rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr n)]
    exact e
  have r : k/(ρ^3*σ p)=σ (x/p) := by rw [eq,mul_div_mul_left _ _ (pow_ne_zero _ h.nz),map_div₀]
  rw [r] at v ⊢
  exact captures hs _ v

include hs h a in
theorem odd_slot (p : PencilSource) (i : Fin 11) (d : ∃ k, degree i=2*k+3)
    (e : A.valuation (FreeRows.vec (inputAt (original K σ) ρ) i)≤A.valuation (ρ^3*σ p))
    (n : ρ^3*σ p≠0) :
    ∃ t, restrictResidue hs t=red A (FreeRows.vec (inputAt (original K σ) ρ) i/(ρ^3*σ p)) := by
  obtain ⟨k,r⟩ := divide_grade a i 3 d
  exact odd_capture hs h p k _ r e n

include hc hs h a in
theorem finite_test (ho : Odd (firstInertia q))
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1)
    (c : A.valuation (inputAt (original K σ) ρ).c≤1) :
    ∃ (u : peakK q) (y : RowInput (peakK q)), Witness u y ∧ y.a=1 ∧
      (u≠0 ∨ y.b≠0 ∨ y.g≠0) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let Y := targetAt (original K σ) ρ
  let w := inputAt (original K σ) ρ
  obtain ⟨s,r,x,z,k⟩ := bounded hc hs ho h a b g t
  have m0 := h.model hc
  obtain ⟨p,m⟩ := origin hc h a b g
  let o := ρ^3*σ p
  have e := (pivot m m0 hc).1
  have vr := r.trans_eq e.symm
  have all := matrix_test m m0 hc (k.mpr c) vr
  have pe := e.ge
  simp only [max_le_iff] at pe
  obtain ⟨u0,ub,ug⟩ := pe
  obtain ⟨k0,k1⟩ := label_image h
  obtain ⟨u,eu⟩ := odd_capture hs h p k0 _ k1 u0 m.nz
  obtain ⟨b',eb⟩ := odd_slot hs h a p 1 ⟨0,rfl⟩ ub m.nz
  obtain ⟨d',ed⟩ := even_capture hs a 2 ⟨2,rfl⟩ m0.d
  obtain ⟨f',ef⟩ := even_capture hs a 3 ⟨3,rfl⟩ m0.f
  obtain ⟨g',eg⟩ := odd_slot hs h a p 4 ⟨2,rfl⟩ ug m.nz
  obtain ⟨x',ex⟩ := even_capture hs a 5 ⟨2,rfl⟩ x
  obtain ⟨t',et⟩ := even_capture hs a 6 ⟨4,rfl⟩ t
  obtain ⟨z',ez⟩ := even_capture hs a 7 ⟨4,rfl⟩ z
  obtain ⟨c',ec⟩ := even_capture hs a 8 ⟨6,rfl⟩ c
  obtain ⟨s',es⟩ := even_capture hs a 9 ⟨5,rfl⟩ s
  obtain ⟨r',er⟩ := odd_slot hs h a p 10 ⟨4,rfl⟩ vr m.nz
  let y : RowInput (peakK q) := ⟨1,b',d',f',g',x',t',z',c',s',r'⟩
  let φ := restrictResidue hs
  have mapped : mapInput (rat φ) y=pack A w o := by
    have one : red A w.a=1 := by rw [show w.a=1 from a,red_one]
    change (⟨φ 1,φ b',φ d',φ f',φ g',φ x',φ t',φ z',φ c',φ s',φ r'⟩ :
      RowInput (ResidueField A))=_
    unfold φ
    rw [pack,one,map_one,eb,ed,ef,eg,ex,et,ez,ec,es,er]
    rfl

  refine ⟨u,y,pullback φ u y ?_,rfl,?_⟩
  · rw [mapped]
    change Witness (restrictResidue hs u) (pack A w o)
    rw [eu]
    exact all
  change u≠0 ∨ b'≠0 ∨ g'≠0
  by_contra! bad
  obtain ⟨hu,hb,hg⟩ := bad
  have small {k : K} (b0 : v k≤v o) (z : red A (k/o)=0) : v k<v o := by
    have q := v.pos_iff.mpr m.nz
    have f := (red_vanish (show v (k/o)≤1 by rw [map_div₀,div_le_one₀ q];exact b0)).mp z
    rw [map_div₀,div_lt_one₀ q] at f
    exact f
  rw [hu,map_zero] at eu
  rw [hb,map_zero] at eb
  rw [hg,map_zero] at eg
  exact e.le.not_gt (max_lt (small u0 eu.symm) (max_lt (small ub eb.symm) (small ug eg.symm)))

#print axioms even_capture
#print axioms odd_slot
#print axioms finite_test
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
