import FirstPeakTenthQuarticMap
import FirstPeakPoleLayerObservation

/-! A single signed specialization for finite and infinite relative constants. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
def family (y : Fin 31 → R) (w : RowInput R) (p z a b o : R) :=
  equations (NormalB.target (labels y o)) (twist w o) (o*p) z a b

theorem family_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R) (w : RowInput R)
    (p z a b o : R) :
    φ ∘ family y w p z a b o=family (φ ∘ y) (mapInput φ w)
      (φ p) (φ z) (φ a) (φ b) (φ o) := by
  rw [family,equations_map _ _ (NormalB.target_top _),labels_map,twist_map,map_mul]
  rfl

def polynomial (y : Fin 31 → R) (w : RowInput R) (p z a b : R) :=
  family (C ∘ y) (mapInput (rat C) w) (C p) (C z) (C a) (C b) X

theorem map_polynomial [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (h : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R)
    (p z a b : R) (i : Fin 8) :
    φ (polynomial y w p z a b i)=family (ψ ∘ y) (mapInput (rat ψ) w)
      (ψ p) (ψ z) (ψ a) (ψ b) (φ X) i := by
  let f := rat φ
  have d : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,h]
  have r : f ∘ (C ∘ y)=ψ ∘ y := funext fun j => h (y j)
  have s (n : R) : f (C n)=ψ n := h n
  have j := family_map f (C ∘ y) (mapInput (rat C) w)
    (C p) (C z) (C a) (C b) X
  simp only [s,r,d] at j
  exact congrFun j i

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

theorem pair_limit (y : Fin 31 → A) (w : RowInput A) (p z a b o : A)
    (nz : o≠0) (hz : residue A o=0)
    (pos : family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (o:K)=0)
    (neg : family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (-(o:K))=0) :
    family (toDual A ∘ y) (mapInput (rat (toDual A)) w) (toDual A p) (toDual A z) (toDual A a)
      (toDual A b) (line _)=0 := by
  funext i
  let P := polynomial y w p z a b i
  have v (t : A) : A.subtype (P.eval t)=family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (t:K) i := by
    let f := A.subtype.comp (evalRingHom t)
    have q := map_polynomial f A.subtype (fun _ => congrArg A.subtype eval_C) y w p z a b i
    rw [show f X=(t:K) from congrArg A.subtype eval_X] at q
    exact q
  have u := opposite (residue A) P o nz hz
    (Subtype.ext ((v o).trans (congrFun pos i))) (Subtype.ext ((v (-o)).trans (congrFun neg i)))
  unfold P at u
  rw [map_polynomial (jet (residue A)) (toDual A) (jet_const _),Direction.jet_X] at u
  exact u
open Dilation
variable {Y : K[X]} {w : RowInput K} {o : K}
omit [Algebra ℚ A] [CharZero (ResidueField A)] in
theorem pair (h : Model A.valuation Y w)
    {y : Fin 31 → K} {x : RowInput K} {p z a b : K}
    (hy : NormalB.target (labels y o)=Y) (hw : twist x o=stub w 0 0 (z*w.s) (z*w.r))
    (hp : o*p=entry Y w) (ht : z*w.t=1) (hb : b=a*(z^2*w.c)) :
    family y x p z a b o=0 ∧ family y x p z a b (-o)=0 := by
  have ny : NormalB.target (labels y (-o))=scale (-1) 32 Y := by rw [←opposite_target,hy]
  have nw : twist x (-o)=stub (dilate (-1) w) 0 0
      (z*(dilate (-1) w).s) (z*(dilate (-1) w).r) := by
    rw [show twist x (-o)=dilate (-1) (twist x o) by norm_num [twist,dilate],hw]
    norm_num [dilate,stub]
  have unit : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have np : -o*p=entry (scale (-1) 32 Y) (dilate (-1) w) := by
    rw [neg_mul,hp,entry,entry,section_dilates unit h.center,(big unit (section_center _ _)).2,
      exact_slot unit 20 11 (by decide)]
    norm_num
  constructor
  · rw [family,hy,hw,hp]
    exact actual h ht hb
  rw [family,ny,nw,np]
  exact actual (PolarLayer.Calc.reflected h) (by norm_num [dilate];exact ht)
    (by norm_num [dilate];exact hb)

def test {F : Type} [Field F] [CharZero F] (u : F) (x : RowInput F) (p a b : F) : Prop :=
  let _ : Algebra ℚ (DualNumber F) := secondDualRatAlgebra _
  let j := algebraMap F (DualNumber F)
  family (j ∘ single u) (mapInput (rat j) x) (j p) 0 (j a) (j b) DualNumber.eps=0

def snapshot (A : ValuationSubring K) (w : RowInput K) (o z : K) : RowInput (ResidueField A) :=
  ⟨red A w.a,red A (w.b/o),red A w.d,red A w.f,red A (w.g/o),0,0,0,0,
    red A (z*w.s),red A (z*w.r/o)⟩

omit [Algebra ℚ A] in
theorem extract [Algebra PencilField K] (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) {z a b : K} (ht : z*w.t=1)
    (hz : A.valuation z<1) (hs : A.valuation (z*w.s)≤1)
    (hr : A.valuation (z*w.r)≤A.valuation o)
    (da : A.valuation a≤1) (db : A.valuation b≤1) (hb : b=a*(z^2*w.c)) :
    test (red A (Y.coeff 29/o)) (snapshot A w o z)
      (red A (entry Y w/o)) (red A a) (red A b) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,cb,cg,cp⟩ := Tenth.sizes m
  have low : A.valuation (z*w.r/o)≤1 := by
    rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr m.nz)]
    exact hr
  let u := liftTo A o m.small.le
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ cb,liftTo A w.d h.d,liftTo A w.f h.f,liftTo A _ cg,
      0,0,0,0,liftTo A _ hs,liftTo A _ low⟩
  have up : twist (mapInput (rat A.subtype) v) (u:K)=stub w 0 0 (z*w.s) (z*w.r) := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),A.subtype 0,A.subtype 0,A.subtype 0,
      A.subtype 0,z*w.s,o*(z*w.r/o)⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero]
    rfl
  have down : mapInput (rat (residue A)) v=snapshot A w o z := by
    have r (x : K) (d : A.valuation x≤1) : rat (residue A) (liftTo A x d)=red A x :=
      (red_of (liftTo A x d)).symm
    simp only [snapshot,mapInput,v,r,map_zero]
  have un : u≠0 := fun d => m.nz (congrArg (fun t : A => (t:K)) d)
  have uz : residue A u=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact m.small
  have f := pair (o:=o) (p:=entry Y w/o) h (Tenth.lifted_up m h) up (mul_div_cancel₀ _ m.nz) ht hb
  have j := pair_limit (Tenth.lifted h m) v (liftTo A _ cp) (liftTo A _ hz.le)
    (liftTo A _ da) (liftTo A _ db) u un uz f.1 f.2
  let φ := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  have d (x : K) (r : A.valuation x≤1) : toDual A (liftTo A x r)=φ (red A x) :=
    congrArg φ (red_of (liftTo A x r)).symm
  have y : toDual A ∘ Tenth.lifted h m=φ ∘ single (red A (Y.coeff 29/o)) := by
    rw [←Tenth.lifted_down m h];rfl
  have q : mapInput (rat (toDual A)) v=mapInput (rat φ) (snapshot A w o z) := by rw [←down];rfl
  rw [y,q,d,d,d,d,(reads.of_lt hz).2,map_zero] at j
  exact j

#print axioms family_map
#print axioms pair_limit
#print axioms pair
#print axioms extract
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
