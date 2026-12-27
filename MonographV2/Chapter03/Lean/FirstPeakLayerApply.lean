import FirstPeakLayerInitial
import SixthBranchForce
import FirstPeakScalar
import FirstPeakLayerCapture

/-! The nine entries that vanish at the regular source are scaled together. The constant c is kept with weight zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge IsLocalRing
open MF25.ReflectionSixthPacket.Lift
variable {K A : Type} [Field K] [CharZero K] [CommRing A]

def grades : Fin 9 → ℕ := ![2,3,1,1,4,1,2,2,2]
def entries (w : RowInput K) (y : K) : Fin 9 → K :=
  ![w.a,w.b/y-2/5,w.d,w.s,w.g/y,w.x,w.t,w.u,w.r/y]

def pack (z c : A) (u : Fin 9 → A) (t : Fin 31 → A) : ℕ → A
  | 0 => z
  | 1 => u 0
  | 2 => u 1
  | 3 => u 2
  | 4 => u 3
  | 5 => u 4
  | 6 => u 5
  | 7 => u 6
  | 8 => u 7
  | 9 => c
  | 10 => u 8
  | 11 => t 30
  | 12 => t 27
  | 13 => t 28
  | 14 => t 25
  | 15 => t 26
  | n+16 => if h : n<31 then t ⟨n,h⟩ else 0

theorem positive (i : Fin 9) : 0<grades i := by fin_cases i <;> decide

theorem pack_slot (z c : A) (u : Fin 9 → A) (t : Fin 31 → A) (j : Fin 31) :
    pack z c u t (index j.val)=t j := by fin_cases j <;> rfl

theorem packing (φ : A →+* K) (z c : A) (u : Fin 9 → A) (t : Fin 31 → A)
    (w : RowInput K) (y : K) (hy : y≠0) (hf : w.f=1) (hc : φ c=w.c)
    (e : Reduction.Represents φ grades (entries w y) (φ z) u) :
    vary (column (φ ∘ pack z c u t)) y=w := by
  have a : w.a=φ z^2*φ (u 0) := e 0
  have b : w.b/y-2/5=φ z^3*φ (u 1) := e 1
  have d : w.d=φ z*φ (u 2) := by rw [←pow_one (φ z)];exact e 2
  have s : w.s=φ z*φ (u 3) := by rw [←pow_one (φ z)];exact e 3
  have g : w.g/y=φ z^4*φ (u 4) := e 4
  have l : w.x=φ z*φ (u 5) := by rw [←pow_one (φ z)];exact e 5
  have q : w.t=φ z^2*φ (u 6) := e 6
  have m : w.u=φ z^2*φ (u 7) := e 7
  have r : w.r/y=φ z^2*φ (u 8) := e 8
  have h : algebraMap ℚ K (2/5)=2/5 := by norm_num
  change (⟨φ z^2*φ (u 0),y*(φ z^3*φ (u 1)+algebraMap ℚ K (2/5)),φ z*φ (u 2),
    1,y*(φ z^4*φ (u 4)),φ z*φ (u 5),φ z^2*φ (u 6),φ z^2*φ (u 7),φ c,
    φ z*φ (u 3),y*(φ z^2*φ (u 8))⟩ : RowInput K)=w
  rw [←a,←b,h,sub_add_cancel,mul_div_cancel₀ _ hy,←d,←hf,←g,mul_div_cancel₀ _ hy,
    ←l,←q,←m,hc,←s,←r,mul_div_cancel₀ _ hy]

omit [CharZero K] in
theorem reduction (V : ValuationSubring K) : Reduction V.valuation V.subtype (residue V) := by
  refine ⟨V.valuation_le_one,fun z hz => ⟨⟨z,V.mem_of_valuation_le_one z hz⟩,rfl⟩,
    ?_,V.subtype_injective⟩
  intro x
  rw [residue_eq_zero_iff,V.valuation_lt_one_iff]
  rfl

#print axioms positive
#print axioms pack_slot
#print axioms packing
#print axioms reduction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! Represent every target label and the nine shrinking inputs at any scale no smaller than the physical parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket
namespace FiniteLayer
open Lift
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {ρ z : K} {Y : K[X]} {w : RowInput K}

def label (K : Type) [Field K] [Algebra PencilField K] (i : Fin 31) :=
  if i.val%2=0 then constants K i else constants K i/constants K 29

def labelsAt (ρ z : K) (i : Fin 31) := (ρ/z)^weight i.val*label K i

omit [CharZero K] in
theorem unit_coeff (hc : CenteredAtZero A.valuation) (i : Fin 31) :
    A.valuation (constants K i)=1 := hc.unit _
      ((map_ne_zero_iff _ (IsFractionRing.injective (MF25.BGenericSquare.P 31) (MF25.BGenericSquare.L 31))).mpr (MvPolynomial.X_ne_zero i))

omit [CharZero K] in
theorem label_bound (hc : CenteredAtZero A.valuation) (i : Fin 31) :
    A.valuation (label K i)=1 := by
  unfold label
  split
  · exact unit_coeff hc i
  rw [map_div₀,unit_coeff hc,unit_coeff hc,div_one]

omit [CharZero K] in
theorem label_size (hc : CenteredAtZero A.valuation) (i : Fin 31) :
    A.valuation (labelsAt ρ z i)=(A.valuation ρ/A.valuation z)^weight i.val := by
  unfold labelsAt
  rw [map_mul,label_bound hc,map_pow,map_div₀,mul_one]

structure Prepared (A : ValuationSubring K) (ρ : K) (Y : K[X]) (w : RowInput K) : Prop where
  model : Model A.valuation Y w
  scale : ρ≠0
  small : A.valuation ρ<1
  target : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i
  unit : w.f=1
  entries : ∀ i, A.valuation (FiniteLayer.entries w (Y.coeff 29) i)<1

structure Physical (A : ValuationSubring K) (ρ : K) (Y : K[X]) (w : RowInput K) : Prop
    extends Prepared A ρ Y w where
  constant : A.valuation w.c≤1

variable (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation)
include h hc

theorem order29 : Y.coeff 29≠0 ∧ A.valuation (Y.coeff 29)≤A.valuation ρ^3 := by
  have eq : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
    rw [show Y.coeff 29=_ from h.target 29,GeometricMass.target,StagesB.scale,dst₁,
      show (29:Fin 31).val%2=1 by decide,pow_one]
    rfl
  rw [eq]
  constructor
  · exact mul_ne_zero (pow_ne_zero _ h.scale) (mul_ne_zero
      (A.valuation.ne_zero_iff.mp ((unit_coeff hc _).trans_ne one_ne_zero)) (parameter_ne K))
  rw [map_mul,map_pow,map_mul,unit_coeff hc,one_mul]
  exact mul_le_of_le_one_right zero_le hc.small.le

theorem labels_eq (hz : z≠0) (c : K) (u : Fin 9 → K) :
    NormalB.target (Direction.labels (targetWord (pack z c u (labelsAt ρ z))) (Y.coeff 29))=Y := by
  have e (i : Fin 31) : Direction.labels (targetWord (pack z c u (labelsAt ρ z)))
      (Y.coeff 29) i=Y.coeff i.val := by
    by_cases last : i.val=29
    · simp [Direction.labels,targetWord,last]
    rw [Direction.labels,targetWord,ite_eq_right last,pack_slot]
    change (if i.val%2=0 then z^weight i.val*labelsAt ρ z i else
      Y.coeff 29*(z^weight i.val*labelsAt ρ z i))=_
    have p : z^weight i.val*labelsAt ρ z i=ρ^weight i.val*label K i := by
      rw [labelsAt,←mul_assoc,←mul_pow,mul_div_cancel₀ _ hz]
    rw [p,h.target,GeometricMass.target,StagesB.scale,dst₁]
    unfold label weight
    rcases Nat.mod_two_eq_zero_or_one i.val with a|a
    · simp [a]
    have nz : constants K 29≠0 :=
      A.valuation.ne_zero_iff.mp ((unit_coeff hc _).trans_ne one_ne_zero)
    have y : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
      rw [show Y.coeff 29=_ from h.target 29,GeometricMass.target,StagesB.scale,dst₁,
        show (29:Fin 31).val%2=1 by decide,pow_one]
      rfl
    simp only [a,one_ne_zero,ite_false,pow_one,y]
    rw [show 32-i.val=3+(29-i.val) by omega,pow_add]
    field_simp
  rw [funext e]
  exact NormalB.centered_series h.model.center

#print axioms unit_coeff
#print axioms label_size
#print axioms order29
#print axioms labels_eq
end FiniteLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! A scale strictly larger than the physical one forces every normalized coordinate to vanish. A maximizing coordinate then gives a contradiction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket
namespace FiniteLayer
open Lift
theorem map_pack {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (z c : A) (u : Fin 9 → A) (t : Fin 31 → A) :
    φ ∘ pack z c u t=pack (φ z) (φ c) (φ ∘ u) (φ ∘ t) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n+16 =>
    rw [Function.comp_apply,pack,pack]
    split
    · rfl
    exact map_zero _

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {ρ z : K} {Y : K[X]} {w : RowInput K}
    (h : Physical A ρ Y w) (hc : CenteredAtZero A.valuation)
include h hc

theorem physical_heads [CharZero (ResidueField A)]
    (ge : A.valuation ρ≤A.valuation z) (lt : A.valuation z<1)
    (u : Fin 9 → A) (hu : Reduction.Represents A.subtype grades (entries w (Y.coeff 29)) z u) :
    Heads (pack 0 (red A w.c) (residue A ∘ u) (red A ∘ labelsAt ρ z)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let z0 := liftTo A z lt.le
  let c := liftTo A w.c h.constant
  have p := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.scale)
  have pz := p.trans_le ge
  have nz := A.valuation.ne_zero_iff.mp pz.ne'
  have bound (i : Fin 31) : A.valuation (labelsAt ρ z i)≤1 := by
    rw [label_size hc]
    exact pow_le_one₀ zero_le ((div_le_one₀ pz).mpr ge)
  let t (i : Fin 31) := liftTo A _ (bound i)
  let x := pack z0 c u t
  obtain ⟨yn,yo⟩ := order29 h.toPrepared hc
  have low : A.valuation (Y.coeff 29)≤A.valuation z^3 :=
    yo.trans (pow_le_pow_left₀ zero_le ge _)
  let y := liftTo A (Y.coeff 29) (low.trans (pow_le_one₀ zero_le lt.le))
  have dy : z0^3 ∣ y := by
    have v : A.valuation (Y.coeff 29/z^3)≤1 := by
      rw [map_div₀,map_pow,div_le_one₀ (pow_pos pz _)]
      exact low
    refine ⟨liftTo A _ v,Subtype.ext ?_⟩
    change Y.coeff 29=z^3*(Y.coeff 29/z^3)
    exact (mul_div_cancel₀ _ (pow_ne_zero _ nz)).symm
  have zero : residue A z0=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact lt
  have sol (i : Fin 11) : family (targetWord (rat A.subtype ∘ x))
      (column (rat A.subtype ∘ x)) (rat A.subtype y) i=0 := by
    change family (targetWord (A.subtype ∘ pack z0 c u t))
      (column (A.subtype ∘ pack z0 c u t)) (Y.coeff 29) i=0
    rw [family,packing A.subtype z0 c u t w _ yn h.unit rfl hu,map_pack]
    have e : A.subtype ∘ t=labelsAt ρ z := rfl
    rw [e,show A.subtype z0=z from rfl,labels_eq h.toPrepared hc nz]
    exact congrFun h.model.solve i
  have g := initial (rat A.subtype) A.subtype_injective (rat (residue A)) x y
    (fun e => nz (congrArg (fun a : A => (a:K)) e)) zero
    (fun e => yn (congrArg (fun a : A => (a:K)) e)) dy sol
  change Heads (residue A ∘ pack z0 c u t) at g
  have e : residue A ∘ t=red A ∘ labelsAt ρ z := funext fun j => (red_of (t j)).symm
  rw [map_pack,zero,e,←red_of c] at g
  exact g

theorem exact_scale [IsAlgClosed K] :
    ∃ u : Fin 9 → A, Reduction.Represents A.subtype grades (entries w (Y.coeff 29)) ρ u := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  apply (reduction A).force grades positive _ h.entries ρ h.scale
  intro z ge lt u hu
  have n := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.scale)
  have sm (i : Fin 31) (e : weight i.val≠0) : red A (labelsAt ρ z i)=0 := by
    have v : A.valuation (labelsAt ρ z i)<1 := by
      rw [label_size hc]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ (n.trans ge)).mpr ge) e
    exact (red_vanish v.le).mpr v
  obtain ⟨s,d,x,r,a,q,b,g,t⟩ := leading _ (physical_heads h hc ge.le lt u hu)
  change residue A (u 0)=(2*red A (labelsAt ρ z 30)-red A (labelsAt ρ z 27))/3 at a
  rw [sm 30 (by decide),sm 27 (by decide)] at a
  rw [mul_zero,sub_zero,zero_div] at a
  change residue A (u 7)=residue A (u 0)/3 at q
  rw [a,zero_div] at q
  have v : residue A (u 6)=0 := by
    change 972*(residue A (u 6)-(2*red A (labelsAt ρ z 30)-red A (labelsAt ρ z 27))/18)^2=
      -48*red A (labelsAt ρ z 28)-5*red A (labelsAt ρ z 27)^2-
      40*red A (labelsAt ρ z 27)*red A (labelsAt ρ z 30)+60*red A (labelsAt ρ z 25)+
      40*red A (labelsAt ρ z 30)^2 at t
    rw [sm 30 (by decide),sm 27 (by decide),sm 28 (by decide),sm 25 (by decide)] at t
    exact eq_zero_of_pow_eq_zero (n:=2) (by linear_combination t/972)
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact d
  · exact s
  · exact g
  · exact x
  · exact v
  · exact q
  exact r

#print axioms map_pack
#print axioms physical_heads
#print axioms exact_scale
end FiniteLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At the physical scale the square equation would descend to the original odd residue field. The tentative sixth root is absent from the resulting equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket
namespace FiniteLayer
open Lift
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem impossible (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q))
    (h : Physical A ρ (targetAt (original K σ) ρ) (inputAt (original K σ) ρ)) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let w := inputAt (original K σ) ρ
  obtain ⟨u,e⟩ := exact_scale h hc
  have v := physical_heads h hc le_rfl h.small u e
  have t : w.t=ρ^2*(u 6:K) := e 6
  have eq : w.t/ρ^2=(u 6:K) := by rw [t,mul_div_cancel_left₀ _ (pow_ne_zero _ h.scale)]
  obtain ⟨k,hk⟩ := fourth_read hs h.unit (eq.symm ▸ A.valuation_le_one (u 6))
  have kr : restrictResidue hs k=residue A (u 6) := by
    rw [←hk.2,show (inputAt (original K σ) ρ).t/ρ^2=(u 6:K) from eq,red_of]
  have tag (j : Fin 31) : labelsAt ρ ρ j=label K j := by
    rw [labelsAt,div_self h.scale,one_pow,one_mul]
  have even (j : Fin 31) (hj : j.val%2=0) :
      restrictResidue hs (peakY q j)=red A (labelsAt ρ ρ j) := by
    rw [tag,label,ite_eq_left hj]
    exact (physical_read hs j).2.symm
  have odd (j : Fin 31) (hj : j.val%2≠0) :
      restrictResidue hs (peakY q j/peakY q 29)=red A (labelsAt ρ ρ j) := by
    rw [tag,label,ite_eq_right hj]
    exact (physical_ratio hs hf hc j).2.symm
  obtain ⟨ind,degree⟩ := odd_labels q hf
  apply no_square _ ind degree k (ind.ne_zero 29)
  apply (restrictResidue hs).injective
  have r27 := odd 27 (by decide)
  have r25 := odd 25 (by decide)
  rw [map_div₀] at r27 r25
  simp only [map_add,map_mul,map_pow,map_sub,map_div₀,map_ofNat,map_neg,
    kr,even 30 (by decide),even 28 (by decide),r27,r25]
  exact (leading _ v).2.2.2.2.2.2.2.2

#print axioms impossible
end FiniteLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
