import FirstPeakTenthVertical
import FirstPeakPoleLayerObservation

/-! Take the opposite signed evaluations before reduction. Both denominator choices occur in the same equation family. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Vertical
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
def family (y : Fin 31 → R) (w : RowInput R) (p z a b l k e o : R) :=
  equations (NormalB.target (labels y o)) (twist w o) (o*p) z a b l k e

theorem family_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R) (w : RowInput R)
    (p z a b l k e o : R) :
    φ ∘ family y w p z a b l k e o=family (φ ∘ y) (mapInput φ w)
      (φ p) (φ z) (φ a) (φ b) (φ l) (φ k) (φ e) (φ o) := by
  rw [family,equations_map _ _ (NormalB.target_top _),labels_map,twist_map,map_mul]
  rfl

def polynomial (y : Fin 31 → R) (w : RowInput R) (p z a b l k e : R) :=
  family (C ∘ y) (mapInput (rat C) w) (C p) (C z) (C a) (C b) (C l) (C k) (C e) X

theorem map_polynomial [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (h : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R)
    (p z a b l k e : R) (i : Fin 9) :
    φ (polynomial y w p z a b l k e i)=family (ψ ∘ y) (mapInput (rat ψ) w)
      (ψ p) (ψ z) (ψ a) (ψ b) (ψ l) (ψ k) (ψ e) (φ X) i := by
  let f := rat φ
  have d : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,h]
  have r : f ∘ (C ∘ y)=ψ ∘ y := funext fun j => h (y j)
  have s (n : R) : f (C n)=ψ n := h n
  have j := family_map f (C ∘ y) (mapInput (rat C) w)
    (C p) (C z) (C a) (C b) (C l) (C k) (C e) X
  simp only [s,r,d] at j
  exact congrFun j i

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

theorem pair_limit (y : Fin 31 → A) (w : RowInput A) (p z a b l k e o : A)
    (nz : o≠0) (hz : residue A o=0)
    (pos : family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (l:K) (k:K) (e:K) (o:K)=0)
    (neg : family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (l:K) (k:K) (e:K) (-(o:K))=0) :
    family (toDual A ∘ y) (mapInput (rat (toDual A)) w) (toDual A p) (toDual A z) (toDual A a)
      (toDual A b) (toDual A l) (toDual A k) (toDual A e) (line _)=0 := by
  funext i
  let P := polynomial y w p z a b l k e i
  have v (t : A) : A.subtype (P.eval t)=family (A.subtype ∘ y) (mapInput (rat A.subtype) w)
       (p:K) (z:K) (a:K) (b:K) (l:K) (k:K) (e:K) (t:K) i := by
    let f := A.subtype.comp (evalRingHom t)
    have q := map_polynomial f A.subtype (fun _ => congrArg A.subtype eval_C) y w p z a b l k e i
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
    {y : Fin 31 → K} {x : RowInput K} {p z a b l k e : K}
    (hy : NormalB.target (labels y o)=Y) (hw : twist x o={w with c:=0}) (hp : o*p=entry Y w)
    (nz : z*w.c=1) (m : b=a*(w.c*w.x)) (n : k=l*(w.c*w.x))
    (t : e=l*(w.c*(w.u-2*w.t))) :
    family y x p z a b l k e o=0 ∧ family y x p z a b l k e (-o)=0 := by
  have ny : NormalB.target (labels y (-o))=scale (-1) 32 Y := by rw [←opposite_target,hy]
  have nw : twist x (-o)={dilate (-1) w with c:=0} := by
    rw [show twist x (-o)=dilate (-1) (twist x o) by norm_num [twist,dilate],hw]
    norm_num [dilate]
  have unit : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have np : -o*p=entry (scale (-1) 32 Y) (dilate (-1) w) := by
    rw [neg_mul,hp,entry,entry,section_dilates unit h.center,(big unit (section_center _ _)).2,
      exact_slot unit 20 11 (by decide)]
    norm_num
  have g := PolarLayer.Calc.reflected h
  constructor
  · rw [family,hy,hw,hp]
    exact actual (w:=w) h nz m n t
  rw [family,ny,nw,np]
  exact actual (w:=dilate (-1) w) g (by norm_num [dilate];exact nz)
    (by norm_num [dilate];exact m) (by norm_num [dilate];exact n)
    (by norm_num [dilate];exact t)

def test {F : Type} [Field F] [CharZero F] (u : F) (x : RowInput F) (a b l k e : F) : Prop :=
  let _ : Algebra ℚ (DualNumber F) := secondDualRatAlgebra _
  let j := algebraMap F (DualNumber F)
  family (j ∘ single u) (mapInput (rat j) x) 0 0 (j a) (j b) (j l) (j k) (j e) DualNumber.eps=0

def snapshot (A : ValuationSubring K) (w : RowInput K) (o : K) : RowInput (ResidueField A) :=
  ⟨1,red A (w.b/o),red A w.d,red A w.f,red A (w.g/o),red A w.x,red A w.t,
    red A w.u,0,0,0⟩

omit [Algebra ℚ A] in
theorem extract [Algebra PencilField K] (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a=1) (hx : A.valuation w.x≤1)
    (ht : A.valuation w.t≤1) (hu : A.valuation w.u≤1) (hs : A.valuation w.s<1)
    (hr : A.valuation w.r<A.valuation o) (hp : A.valuation (entry Y w)<A.valuation o)
    (hc0 : 1<A.valuation w.c)
    {a b l k e : K} (da : A.valuation a≤1) (db : A.valuation b≤1)
    (dl : A.valuation l≤1) (dk : A.valuation k≤1) (de : A.valuation e≤1)
    (b0 : b=a*(w.c*w.x)) (k0 : k=l*(w.c*w.x)) (e0 : e=l*(w.c*(w.u-2*w.t))) :
    test (red A (Y.coeff 29/o)) (snapshot A w o)
      (red A a) (red A b) (red A l) (red A k) (red A e) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  obtain ⟨_,cb,cg,cp⟩ := Tenth.sizes m
  have low {x : K} (t : A.valuation x<A.valuation o) : A.valuation (x/o)<1 := by
    rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr m.nz)]
    exact t
  have cz : A.valuation w.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hc0
  let u := liftTo A o m.small.le
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ cb,liftTo A w.d h.d,liftTo A w.f h.f,liftTo A _ cg,
      liftTo A _ hx,liftTo A _ ht,liftTo A _ hu,0,liftTo A _ hs.le,liftTo A _ (low hr).le⟩
  have up : twist (mapInput (rat A.subtype) v) (u:K)={w with c:=0} := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),w.x,w.t,w.u,A.subtype 0,w.s,o*(w.r/o)⟩ :
      RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero]
  have down : mapInput (rat (residue A)) v=snapshot A w o := by
    have r (x : K) (d : A.valuation x≤1) : rat (residue A) (liftTo A x d)=red A x :=
      (red_of (liftTo A x d)).symm
    simp only [snapshot,mapInput,v,r,map_zero,(reads.of_lt (low hr)).2,
      (reads.of_lt hs).2,ha,red_one]
  have un : u≠0 := fun d => m.nz (congrArg (fun t : A => (t:K)) d)
  have uz : residue A u=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact m.small
  have f := pair (o:=o) (p:=entry Y w/o) (z:=w.c⁻¹) h (Tenth.lifted_up m h) up
    (mul_div_cancel₀ _ m.nz) (inv_mul_cancel₀ (A.valuation.pos_iff.mp (zero_lt_one.trans hc0))) b0 k0 e0
  have j := pair_limit (Tenth.lifted h m) v (liftTo A _ cp) (liftTo A _ cz.le) (liftTo A _ da)
    (liftTo A _ db) (liftTo A _ dl) (liftTo A _ dk) (liftTo A _ de) u un uz f.1 f.2
  let φ := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  have d (x : K) (r : A.valuation x≤1) : toDual A (liftTo A x r)=φ (red A x) :=
    congrArg φ (red_of (liftTo A x r)).symm
  have y : toDual A ∘ Tenth.lifted h m=φ ∘ single (red A (Y.coeff 29/o)) := by
    rw [←Tenth.lifted_down m h];rfl
  have q : mapInput (rat (toDual A)) v=mapInput (rat φ) (snapshot A w o) := by rw [←down];rfl
  rw [y,q,d,d,d,d,d,d,d,(reads.of_lt (low hp)).2,(reads.of_lt cz).2,map_zero] at j
  exact j

#print axioms family_map
#print axioms pair_limit
#print axioms pair
#print axioms extract
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
