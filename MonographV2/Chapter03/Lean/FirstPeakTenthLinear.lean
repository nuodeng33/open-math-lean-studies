import FirstPeakTenthLinearCert
import FirstPeakTenthLinearTable
import FirstPeakSixRead
import FirstPeakSixColumn
import FirstPeakTenthIntegral
import FirstPeakTenthLift
import FirstPeakFinite

/-! Projection onto the signed linear displacement, also valid over the residue algebra of dual numbers. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
namespace Linear
set_option maxHeartbeats 9800000
set_option maxRecDepth 52000
section
def L (j : ℕ) := Expr.lit (diff 0 T V W j)
def P (j : ℕ) := Expr.lit (diff 0 M T V j)
def Z : Expr := .lit []
def u (i : ℕ) : Expr := .lit (atom i 0)

variable {K : Type} [CommRing K] [Algebra ℚ K] (x : ℕ → K)

def data (x : ℕ → K) : RowInput K :=
  ⟨1,0,x 1,x 2,0,0,x 3,0,x 4,0,x 5⟩

theorem zero_read : Z.read x=0 := rfl

theorem var_read {i : ℕ} (hi : i<42) : (u i).read x=x (i+1) := by
  change value x (atom i 0)=_
  rw [value_atom _ hi (by decide),pow_zero,one_mul]

theorem target : poly x Y=(X:K[X])^32 := by
  have hz : value x []=0 := rfl
  have ho : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,hz,ho,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

variable [Nontrivial K] (hx : x 0^(0+1)=0)
include hx

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (data x) 0=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 0 p Z=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 0 p (u i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (var_read _ hi)
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact (Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 10) (num 1)=true)).trans
      (by rw [num_read,map_one];rfl)
  · rw [←slot_read]; exact z (slot T 9) (by decide +kernel)
  · rw [←slot_read]; exact b (slot T 8) 0 (by decide) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read]; exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx]; exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]; exact b (L 6) 1 (by decide) (by decide +kernel)
  · rw [←readL x hx]; exact z (L 5) (by decide +kernel)
  · rw [←readP x hx]
    exact z (P 11) (by decide +kernel)
  · rw [←readP x hx]; exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,mul_zero]
    exact z (P 9) (by decide +kernel)

end

def Dslot (i : ℕ) :=
  slot T i+u 2*slot W i+Z+(if i=1 then u 4 else Z)+(if i=0 then u 3 else Z)
def testD : Bool := (List.range 13).all fun j => Expr.agrees 0 (slot D j) (Dslot j)
def rem (i : ℕ) := Expr.lit (diff 0 Y D Q i)
def row (i : ℕ) := rem i-rem 8*slot V i

theorem agreesD : testD=true := by decide +kernel

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)

theorem read_ite (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem read_Dslot (i : ℕ) :
    (Dslot i).read x=(dFactor (poly x T) (poly x W) (data x).t (data x).c
      (data x).s (data x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,read_ite,zero_read,
    var_read x (by decide : 2<42),var_read x (by decide : 4<42),var_read x (by decide : 3<42)]
  rw [show (data x).s=0 from rfl,ite_self]
  rw [mul_ite,mul_one,mul_zero]
  rfl

section
variable [Nontrivial R] (hx : x 0^(0+1)=0)
include hx

theorem D_eq : (trial (poly x Y) (data x) 0).D=poly x D := by
  let d := trial (poly x Y) (data x) 0
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp agreesD i (List.mem_range.mpr hi))
    rw [slot_read,read_Dslot,←w_eq x hx] at e
    rw [trial,prefix_eq x hx]
    exact e.symm
  · have ht : Centered d.T 12 := prefix_top _ _ _
    have h : Centered d.D 12 :=
      dFactor_center ht (w_top (centered x (by decide) topY) ht) _ _ _ _
    rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem R_eq (j : ℕ) : (rem j).read x=(trial (poly x Y) (data x) 0).Remainder.coeff j := by
  rw [Division.Remainder,D_eq x hx]
  change _=(poly x Y %ₘ poly x D).coeff j
  rw [(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ j

theorem row_eq (j : ℕ) : (row j).read x=(trial (poly x Y) (data x) 0).projected j := by
  rw [row,Expr.read_sub,Expr.read_mul,R_eq x hx,R_eq x hx,slot_read,←v_eq x hx,
    trial,prefix_eq x hx]
  rfl
end


variable [Nontrivial R]

theorem excluded (d f t c r : R) (hr : r≠0)
    (h : Direction.Low (trial ((X:R[X])^32) ⟨1,0,d,f,0,0,t,0,c,0,r⟩ 0)) : False := by
  let v : ℕ → R
    | 1 => d
    | 2 => f
    | 3 => t
    | 4 => c
    | 5 => r
    | _ => 0
  have nz : v 0^(0+1)=0 := by rw [pow_one];rfl
  have eq (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      (row i).read v=0 := by
    rw [row_eq v nz,target]
    exact h i hi
  have z (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3)
      (p : Integer.IP) (ok : Expr.agrees 0 (num 162*row i) (.lit (Integer.rat p))=true) :
      interpret v p=0 := by
    rw [←interpret_rat]
    have e := Expr.eq_of_agrees v nz ok
    rw [Expr.read_mul,eq i hi,mul_zero] at e
    exact e.symm
  apply contradiction v hr
  intro k hk
  simp only [allRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨bounded9.1,bounded9.2,z 9 (by decide) A9 (by decide +kernel)⟩
  · exact ⟨bounded7.1,bounded7.2,z 7 (by decide) A7 (by decide +kernel)⟩
  · exact ⟨bounded5.1,bounded5.2,z 5 (by decide) A5 (by decide +kernel)⟩
  · exact ⟨bounded3.1,bounded3.2,z 3 (by decide) A3 (by decide +kernel)⟩
  · exact ⟨bounded6.1,bounded6.2,z 6 (by decide) A6 (by decide +kernel)⟩
  exact ⟨bounded10.1,bounded10.2,z 10 (by decide) A10 (by decide +kernel)⟩

#print axioms prefix_eq
#print axioms D_eq
#print axioms row_eq
#print axioms excluded
end Linear
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Eliminate an isolated linear displacement, whether its physical leading coefficient is zero or a unit. -/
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
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (t : A.valuation w.t≤1) (c : A.valuation w.c≤1)
    (s : A.valuation w.s≤1) (r0 : A.valuation o<A.valuation w.r)

include m h hc t c s r0 in
theorem forced_shift : A.valuation w.s<1 := by
  let v := A.valuation
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  let P := pOf Y T
  let O := Y%ₘT
  let p := P.coeff 11
  have k := graded m h hc
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have low : v p≤v o := (k.p 11).2 (by decide)
  have mul {x y : K} (x0 : v x≤1) (y0 : v y≤v o) : v (x*y)≤v o := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le x0).trans y0
  have rev {x y : K} (x0 : v x≤v o) (y0 : v y≤1) : v (x*y)≤v o := by
    rw [mul_comm]
    exact mul y0 x0
  have b : v (2*w.s*w.r)≤v o := by
    rw [show 2*w.s*w.r=w.t*(P.coeff 7-p*V.coeff 4)-O.coeff 11-w.s*p*W.coeff 2+w.c*p by
      have e := (top h).1
      change 0=O.coeff 11-w.t*(P.coeff 7-p*V.coeff 4)+w.s*p*W.coeff 2-w.c*p+2*w.s*w.r at e
      linear_combination -e]
    exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (mul t (v.map_sub_le ((k.p 7).2 (by decide)) (rev low (k.v0 4).1)))
      ((k.o 11).2 (by decide))) (rev (mul s low) (k.w 2).1)) (mul c low)
  rw [map_mul,map_mul,two,one_mul] at b
  by_contra! e
  exact b.not_gt (r0.trans_le (le_mul_of_one_le_left zero_le e))

include m h hc in
theorem first_order [CharZero (ResidueField A)] (a : w.a=1)
    (t : A.valuation w.t≤1) (c : A.valuation w.c≤1)
    (s : A.valuation w.s<1) (r : A.valuation w.r<1)
    (rr : A.valuation o<A.valuation w.r) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let _ : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _
  let v := A.valuation
  let z := w.r
  have pos : 0<v z := (v.pos_iff.mpr m.nz).trans rr
  have nz := v.pos_iff.mp pos
  have e := m.largest.ge
  simp only [max_le_iff] at e
  obtain ⟨e1,e2,e3,e4⟩ := e
  have sc : Scale v Y w z := by
    refine ⟨nz,r,?_,fun i a b => (m.lower i a b).trans rr⟩
    rw [max_eq_right (e4.trans rr.le),max_eq_right (e3.trans rr.le),
      max_eq_right (e2.trans rr.le),max_eq_right (e1.trans rr.le)]
  let q := liftTo A z r.le
  have small {x : K} (u : v x≤v o) : v (x/z)<1 := by
    rw [map_div₀,div_lt_one₀ pos]
    exact u.trans_lt rr
  let p := liftTo A _ (small e4).le
  let u := Direction.lifted h sc
  let b : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ (small e2).le,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ (small e3).le,0,liftTo A w.t t,0,liftTo A w.c c,liftTo A w.s s.le,1⟩
  have up : vary (mapInput (rat A.subtype) b) (q:K)=stub w w.t w.c w.s w.r := by
    change (⟨w.a,z*(w.b/z),w.d,w.f,z*(w.g/z),0,w.t,0,w.c,w.s,z*A.subtype 1⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz,map_one,mul_one]
    rfl
  have un : q≠0 := fun k => nz (congrArg (fun t : A => (t:K)) k)
  have sol (i : Fin 11) (hi : 4 ≤ i.val) :
      family false (A.subtype ∘ u) (mapInput (rat A.subtype) b) (A.subtype 0)
        (p:K) (q:K) i=0 := by
    rw [Direction.family,show NormalB.target (labels (A.subtype ∘ u) (q:K))=Y from
      Direction.lifted_up sc h,up,show (q:K)*(p:K)=entry Y w from mul_div_cancel₀ _ nz,
      piece,ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_left hi]
    exact (low_vector _ 0).mp h.actual_projection i hi
  let j := algebraMap (ResidueField A) (DualNumber (ResidueField A))
  let l : DualNumber (ResidueField A) := DualNumber.eps
  have dd (k : K) (u : v k≤1) : toDual A (liftTo A k u)=j (red A k) :=
    congrArg j (red_of (liftTo A k u)).symm
  have tiny {k : K} (e : v k<1) : red A k=0 := (red_vanish e.le).mpr e
  have down :
      vary (mapInput (rat (toDual A)) b) l=
        ⟨1,0,j (red A w.d),j (red A w.f),0,0,j (red A w.t),0,j (red A w.c),0,l⟩ := by
    change (⟨toDual A (liftTo A w.a h.a),l*toDual A (liftTo A _ (small e2).le),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      l*toDual A (liftTo A _ (small e3).le),0,toDual A (liftTo A w.t t),0,
      toDual A (liftTo A w.c c),toDual A (liftTo A w.s s.le),l*toDual A 1⟩ :
        RowInput (DualNumber (ResidueField A)))=_
    have p1 : red A w.a=1 := by rw [a,red_one]
    simp only [dd,(tiny (small e2)),(tiny (small e3)),
      (tiny s),p1,map_one,map_zero,mul_zero,mul_one]
  have low : toDual A p=0 := by
    rw [show toDual A p=j (red A (entry Y w/z)) from dd _ _,(tiny (small e4)),
      map_zero]
  have y : toDual A ∘ u=single 0 := by
    have e : toDual A ∘ u=j ∘ single (red A (Y.coeff 29/z)) := by
      rw [←Direction.lifted_down sc h]
      rfl
    rw [e,(tiny (small e1))]
    funext i
    simp [single]
  have nl : l≠0 := by
    intro zero
    have e := congrArg (fun a : DualNumber (ResidueField A) => a.snd) zero
    exact one_ne_zero e
  apply Linear.excluded (j (red A w.d)) (j (red A w.f)) (j (red A w.t))
    (j (red A w.c)) l nl
  apply (low_vector _ 0).mpr
  intro i hi
  have score := collapse_single false u b 0 p q un r i (sol i hi)
  change family false (toDual A ∘ u) _ _ (toDual A p) l i=0 at score
  rw [Direction.family,y,Direction.square_label,down,low,mul_zero,map_zero,zero_mul,add_zero,piece,
    ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_left hi] at score
  exact score

include m h hc t c s r0 in
theorem pure_linear (a : w.a=1) (r : A.valuation w.r≤1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have low := forced_shift m h hc t c s r0
  rcases r.lt_or_eq with e|e
  · exact first_order m h hc a t c low e r0
  let _ : Algebra ℚ A := Model.ringStructure hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  have e1 := m.largest.ge
  simp only [max_le_iff] at e1
  obtain ⟨_,b,g,k⟩ := e1
  have a' : red A w.a=1 := by rw [a,red_one]
  have tiny {k : K} (e : A.valuation k<1) : red A k=0 := (red_vanish e.le).mpr e
  have z : residue A p=0 := (red_of p).symm.trans (tiny (k.trans_lt m.small))
  apply Linear.excluded (red A w.d) (red A w.f) (red A w.t) (red A w.c) (red A w.r)
    (fun x => ((red_vanish r).mp x).ne e)
  intro i hi
  have u := h.reduced_projection p (liftTo A w.t t) (liftTo A w.c c) (liftTo A w.s s)
    (liftTo A w.r r) rfl rfl rfl rfl rfl i hi
  rw [z,shadow,a',(tiny (b.trans_lt m.small)),(tiny (g.trans_lt m.small)),
    (tiny low)] at u
  exact u

#print axioms forced_shift
#print axioms first_order
#print axioms pure_linear
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
