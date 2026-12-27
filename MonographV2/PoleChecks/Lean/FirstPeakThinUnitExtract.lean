import FirstPeakThinUnitMixed
import FirstPeakTenthShift
import FirstPeakThinWindow

/-! Integral signed specialization for the three odd components, with an undivided bound for the sixth row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Tenth Direction PencilTwist
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def family (y : Fin 31 → R) (w : RowInput R) (p z q o : R) :=
  signal (trial (NormalB.target (labels y o)) (vary w o) (o*p)) z q

theorem family_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R) (w : RowInput R)
    (p z q o : R) :
    φ ∘ family y w p z q o=family (φ ∘ y) (mapInput φ w) (φ p) (φ z) (φ q) (φ o) := by
  funext i
  rw [Function.comp_apply,family,family,←labels_map,←vary_map,←map_mul,
    ←trial_map φ (NormalB.target_top _)]
  exact (signal_map φ.toRingHom _ (NormalB.target_top _) (prefix_top _ _ _) z q i).symm

def polynomial (y : Fin 31 → R) (w : RowInput R) (p z q : R) :=
  family (C ∘ y) (mapInput (rat C) w) (C p) (C z) (C q) X

theorem map_polynomial [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (h : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R)
    (p z q : R) (i : Fin 4) :
    φ (polynomial y w p z q i)=family (ψ ∘ y) (mapInput (rat ψ) w)
      (ψ p) (ψ z) (ψ q) (φ X) i := by
  let f := rat φ
  have d : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,h]
  have r : f ∘ (C ∘ y)=ψ ∘ y := funext fun j => h (y j)
  have s (n : R) : f (C n)=ψ n := h n
  have j := family_map f (C ∘ y) (mapInput (rat C) w) (C p) (C z) (C q) X
  simp only [s,r,d] at j
  exact congrFun j i

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

theorem specialize (y : Fin 31 → A) (w : RowInput A) (p z q o : A)
    (nz : o≠0) (hz : residue A o=0) :
    let d := family (A.subtype ∘ y) (mapInput (rat A.subtype) w) (p:K) (z:K) (q:K) (o:K)
    let j := family (toDual A ∘ y) (mapInput (rat (toDual A)) w)
      (toDual A p) (toDual A z) (toDual A q) (line _)
    A.valuation (d 1)≤1 ∧ ∀ i, i≠1 → ∃ x : ResidueField A,
      reads A (d i/(o:K)) x ∧ j i=line _*embed _ x := by
  let Y := A.subtype ∘ y
  let v := mapInput (rat A.subtype) w
  let P := polynomial y w p z q
  have up (t : A) (i : Fin 4) :
      A.subtype ((P i).eval t)=family Y v (p:K) (z:K) (q:K) (t:K) i := by
    let f := A.subtype.comp (evalRingHom t)
    have s := map_polynomial f A.subtype (fun _ => congrArg A.subtype eval_C) y w p z q i
    rw [show f X=(t:K) from congrArg A.subtype eval_X] at s
    exact s
  dsimp only
  constructor
  · rw [←up]
    exact (read_scalar ((P 1).eval o)).1
  intro i hi
  have zero : (P i).eval 0=0 := by
    apply A.subtype_injective
    rw [up,map_zero]
    change family Y v _ _ _ 0 i=0
    rw [family,zero_mul]
    refine at_zero (NormalB.target_top _) ?_ ?_ i hi
    · rw [opposite_target,neg_zero]
    norm_num [scaledInputs,vary]
  obtain ⟨b,f,k⟩ := odd_divide (P i) o hz zero
  unfold P at k
  rw [map_polynomial (jet (residue A)) (toDual A) (jet_const _),Direction.jet_X] at k
  refine ⟨residue A b,?_,k⟩
  have nonzero : A.subtype o≠0 := (map_ne_zero_iff _ A.subtype_injective).mpr nz
  change reads A (family Y v (p:K) (z:K) (q:K) (o:K) i/A.subtype o) _
  rw [←up,f,_root_.map_mul,mul_div_cancel_left₀ _ nonzero]
  exact read_scalar b

#print axioms family_map
#print axioms map_polynomial
#print axioms specialize
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Evaluate all four observations on the actual reciprocal chart. The odd outputs are divided by the selected amplitude. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Tenth Direction PencilTwist Support
variable {F : Type} [Field F] [CharZero F]
local instance : Algebra ℚ (DualNumber F) := secondDualRatAlgebra _
local notation "ε" => line F
local notation "ι" => embed F

theorem first_order (u : F) (w : RowInput F) (a : w.a=0) (f : w.f=1)
    (hl : 3*u-8*w.b=0) :
    let d := point w u 0
    d.N=ε*ι (-2*w.g/3) ∧ mix d 0 0=ε*ι (-4*w.g/3) := by
  let d := point w u 0
  let x := headWord w.a u w.b w.d w.f w.g 0
  have nilx : x 0^(1+1)=0 := nil
  have ld : 3*x 1-8*x 2=0 := by
    change 3*ι u-8*ι w.b=0
    simpa only [map_mul,map_sub,map_ofNat,map_zero] using congrArg ι hl
  obtain ⟨r,a0,k⟩ := leading x nilx (show x 7=0 by change ι w.a=0;rw [a,map_zero]) ld
  obtain ⟨_,b,l⟩ := section_edges x nilx
  change d.B-2*d.l=x 0*(3*x 1-8*x 2) at b
  change d.l=x 0*(3*x 2-x 1) at l
  have bs : d.B=2*d.l := sub_eq_zero.mp (by rw [b,ld,mul_zero])
  have ls : d.l^2=0 := by rw [l,mul_pow,show x 0^2=0 from nilx,zero_mul]
  obtain ⟨h,j,n⟩ := recover w u 0
  change d.H=ε*ι (-5*w.a*(3*u-8*w.b)) at h
  change d.J=ε*ι (Tenth.J w.a u w.b w.d 0) at j
  change d.N=ε*ι (Tenth.N w.a u w.b w.d w.f w.g) at n
  rw [a] at h j n
  rw [f] at n
  simp only [Tenth.J,mul_zero,zero_mul,sub_zero,zero_div,map_zero] at j h
  have f' : d.F=1 := by change ι w.f=1;rw [f,map_one]
  have p : d.P=0 := by change ε*ι 0=0;rw [map_zero,mul_zero]
  have yc : Centered (yTop u) 32 := by
    rw [yTop,←square_label]
    exact NormalB.target_top _
  have g : Rescaled.Good d := sound yc _ _
  have v := mixed_zero g rfl rfl a0 bs f' k j h p ls
  change 3*(d.V.coeff 1-d.l*d.V.coeff 4+d.G*d.V.coeff 2)= -2*d.G + -2*d.F*d.G at r
  rw [←v,f',show d.G=ε*ι w.g from rfl] at r
  constructor
  · rw [n,show Tenth.N (0:F) u w.b w.d 1 w.g= -2*w.g/3 by unfold Tenth.N;ring]
  have t : 3*(-4*w.g/3)= -4*w.g := by ring
  apply ((isUnit_iff_ne_zero.mpr (by norm_num : (3:F)≠0)).map ι).mul_left_cancel
  rw [mul_left_comm (ι 3) ε,←map_mul,t,map_mul,map_neg,map_ofNat,map_ofNat]
  linear_combination r

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K}
structure Limits (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  n : reads A ((Thin.input Y w w.t⁻¹).N/o) (-2*red A (w.g/o)/3)
  j : reads A (Constant.J Y w/o) 0
  six : A.valuation (beta (Thin.input Y w w.t⁻¹) w.t⁻¹ ((w.t⁻¹)^2*w.c) 6)≤1
  five : A.valuation (beta (Thin.input Y w w.t⁻¹) w.t⁻¹ ((w.t⁻¹)^2*w.c) 5/o)≤1
  three : reads A (mix (Thin.input Y w w.t⁻¹) w.t⁻¹ ((w.t⁻¹)^2*w.c)/o)
    (-4*red A (w.g/o)/3)

theorem extract [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (h : Narrow A Y w o) (a : A.valuation w.a<1) : Limits A Y w o := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let m := h.active
  let z := w.t⁻¹
  let q := z^2*w.c
  let x := pointed A w o
  let σ := red A (Y.coeff 29/o)
  let u := liftTo A o m.small.le
  obtain ⟨cy,cb,cg,cp⟩ := Tenth.sizes m
  have lt {x : K} (l : A.valuation x<A.valuation o) : A.valuation (x/o)<1 := by
    rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr m.nz)]
    exact l
  let v : RowInput A :=
    ⟨liftTo A w.a h.model.a,liftTo A _ cb,liftTo A w.d h.model.d,liftTo A _ h.model.f,
      liftTo A _ cg,0,0,0,0,liftTo A _ h.x.le,liftTo A _ (lt h.r).le⟩
  have up : vary (mapInput (rat A.subtype) v) (u:K)=stub w 0 0 (z*w.s) (z*w.r) := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,A.subtype 0,0,A.subtype 0,
      z*w.s,o*(z*w.r/o)⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero]
    rfl
  have un : u≠0 := fun d => m.nz (congrArg (fun t : A => (t:K)) d)
  have uz : residue A u=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact m.small
  let j := embed (ResidueField A)
  let l := line (ResidueField A)
  have dd (k : K) (r : A.valuation k≤1) : toDual A (liftTo A k r)=j (red A k) :=
    congrArg j (red_of (liftTo A k r)).symm
  have down : vary (mapInput (rat (toDual A)) v) l=Head.raw (headWord x.a σ x.b x.d x.f x.g 0) := by
    change (⟨toDual A (liftTo A w.a h.model.a),l*toDual A (liftTo A _ cb),
      toDual A (liftTo A w.d h.model.d),toDual A (liftTo A _ h.model.f),
      l*toDual A (liftTo A _ cg),0,toDual A 0,0,toDual A 0,toDual A (liftTo A _ h.x.le),
      l*toDual A (liftTo A _ (lt h.r).le)⟩ : RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,(reads.of_lt h.x).2,(reads.of_lt (lt h.r)).2,map_zero,mul_zero]
    rfl
  have y : toDual A ∘ lifted h.model m=single (j σ) := by
    have e : toDual A ∘ lifted h.model m=j ∘ single σ := by
      change _=j ∘ single (red A (Y.coeff 29/o))
      rw [←lifted_down m h.model]
      rfl
    rw [e]
    funext i
    by_cases eq29 : i.val=29 <;> simp [single,eq29]
  let pp := liftTo A _ cp
  let zz := liftTo A _ h.z.le
  let qq := liftTo A _ h.q.le
  have lo : family (A.subtype ∘ lifted h.model m) (mapInput (rat A.subtype) v)
      (pp:K) (zz:K) (qq:K) (u:K)=signal (Thin.input Y w z) z q := by
    rw [family,show NormalB.target (labels (A.subtype ∘ lifted h.model m) (u:K))=Y from
      lifted_up m h.model,up,show (u:K)*(pp:K)=entry Y w from mul_div_cancel₀ _ m.nz]
    rfl
  have hi : family (toDual A ∘ lifted h.model m) (mapInput (rat (toDual A)) v)
      (toDual A pp) (toDual A zz) (toDual A qq) l=signal (point x σ 0) 0 0 := by
    rw [family,y,square_label,down,show toDual A pp=j 0 from
        (dd _ cp).trans (congrArg j (reads.of_lt (lt h.p)).2),
      show toDual A zz=0 from (dd _ h.z.le).trans (by rw [(reads.of_lt h.z).2,map_zero]),
      show toDual A qq=0 from (dd _ h.q.le).trans (by rw [(reads.of_lt h.q).2,map_zero])]
    rfl
  have e := specialize (lifted h.model m) v pp zz qq u un uz
  dsimp only at e
  rw [lo,hi] at e
  have f : x.f=1 := by change red A w.f=1;rw [h.unit,red_one]
  have a' : x.a=0 := (reads.of_lt a).2
  have k : 3*σ-8*x.b=0 := by
    have r : reads A (8*(w.b/o)) (8*red A (w.b/o)) := by
      convert (reads.of_le cb).twice.twice.twice using 1 <;> ring
    have d := (Tail.Quartic.triple (reads.of_le cy)).sub r
    rw [show 3*(Y.coeff 29/o)-8*(w.b/o)=(3*Y.coeff 29-8*w.b)/o by ring] at d
    exact d.2.symm.trans (reads.of_lt (lt h.l)).2
  obtain ⟨n,t⟩ := first_order σ x a' f k
  have match_eq {a b : ResidueField A} (eq : l*j a=l*j b) : a=b := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,mul_sub,sub_eq_zero]
    exact eq
  obtain ⟨a₀,r₀,e₀⟩ := e.2 0 (by decide)
  obtain ⟨_,r₂,_⟩ := e.2 2 (by decide)
  obtain ⟨a₃,r₃,e₃⟩ := e.2 3 (by decide)
  have rj := read_j m h.model hc
  change reads A _ (Tenth.J x.a σ x.b x.d (red A (entry Y w/o))) at rj
  rw [a',(reads.of_lt (lt h.p)).2,Tenth.J] at rj
  simp only [zero_mul,mul_zero,sub_zero,zero_div] at rj
  rw [show a₀= -2*x.g/3 from match_eq (e₀.symm.trans n)] at r₀
  rw [show a₃= -4*x.g/3 from match_eq (e₃.symm.trans t)] at r₃
  exact ⟨r₀,rj,e.1,r₂.1,r₃⟩

#print axioms first_order
#print axioms extract
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
