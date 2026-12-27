import SixthBranchDifferential
import SixthBranchPairs
import Mathlib.Algebra.MvPolynomial.Rename

/-! Uniqueness over a local ring, with no completeness or discreteness
requirement. A finite difference is factored exactly, and its reduction
is the ordinary Jacobian at the common residue point. -/
namespace MF25.ReflectionSixthPacket.Lift
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 21000
variable {R K : Type} [CommRing R] [Field K] {n : ℕ}

theorem reduce_eval (f : R →+* K) (x : Fin n → R) (p : MvPolynomial (Fin n) R) :
    f (eval x p)=eval₂Hom f (f ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,eval_X,eval₂Hom_X'];rfl

theorem difference (f : R →+* K) {x y : Fin n → R} (eq : f ∘ x=f ∘ y)
    (p : MvPolynomial (Fin n) R) :
    ∃ m : Fin n → R, eval x p - eval y p = ∑ i, m i*(x i-y i) ∧
      ∀ i, f (m i)=eval₂Hom f (f ∘ x) (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,e,g⟩ := hp
    obtain ⟨r,h,j⟩ := hq
    refine ⟨m+r,?_,?_⟩
    · simp only [map_add,add_sub_add_comm,e,h,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    · intro i
      rw [Pi.add_apply,map_add,g,j,map_add,map_add]
  | mul_X p j hp =>
    obtain ⟨m,e,g⟩ := hp
    refine ⟨fun i => m i*x j + eval y p*Pi.single (M:=fun _ : Fin n => R) i 1 j,?_,?_⟩
    · simp only [map_mul,eval_X,add_mul,Finset.sum_add_distrib]
      have u : (∑ i, (eval y p*Pi.single (M:=fun _ : Fin n => R) i 1 j)*(x i-y i)) =
          eval y p*(x j-y j) := by simp [Pi.single_apply]
      have w : (∑ i, m i*x j*(x i-y i)) = (eval x p-eval y p)*x j := by
        rw [e,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [u,w]
      ring
    · intro i
      simp only [map_add,map_mul,g,pderiv_mul,pderiv_X,eval₂Hom_X',reduce_eval,←eq]
      by_cases e : j=i <;> simp [e]

theorem unique_local (f : R →+* K) (reflect : ∀ r : R, f r≠0 → IsUnit r)
    (p : Fin n → MvPolynomial (Fin n) R) {x y : Fin n → R}
    (hx : ∀ i, eval x (p i)=0) (hy : ∀ i, eval y (p i)=0)
    (eq : f ∘ x=f ∘ y) (simple : (matrix f p (f ∘ x)).det ≠ 0) : x=y := by
  choose m hm hr using fun i => difference f eq (p i)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of m
  have ha : A.map f = matrix f p (f ∘ x) := by
    ext i j
    exact hr i j
  have unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply reflect
    rw [RingHom.map_det]
    exact (congrArg Matrix.det ha).trans_ne simple
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_isUnit unit
  rw [Matrix.mulVec_zero]
  funext i
  change (∑ j, m i j*(x j-y j)) = 0
  rw [←hm,hx,hy,sub_zero]

theorem unique_by_dual (f : R →+* K) (reflect : ∀ r : R, f r≠0 → IsUnit r)
    (p : Fin n → MvPolynomial (Fin n) R) {x y : Fin n → R}
    (hx : ∀ i, eval x (p i)=0) (hy : ∀ i, eval y (p i)=0)
    (eq : f ∘ x=f ∘ y)
    (rigid : ∀ v, (∀ i, eval₂Hom (scalar f) (along (f ∘ x) v) (p i)=0) → v=0) : x=y :=
  unique_local f reflect p hx hy eq (simple_of_dual f p _ (fun i => by
    rw [←reduce_eval,hx,map_zero]) rigid)

#print axioms difference
#print axioms unique_local
#print axioms unique_by_dual
end
end MF25.ReflectionSixthPacket.Lift

/-! Add the unit part of the parameter to the eleven chart unknowns.
The last equation cuts it out without first taking a root. Its derivative
in that variable is a unit at every solution on the punctured chart. -/
namespace MF25.ReflectionSixthPacket.Lift
open MvPolynomial RatJet RatJet.Sixth RatJet.Sixth.Solution TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

variable {K R : Type} [Field K] [CharZero K] [CommRing R]
abbrev Full (A : Type) := Fin 12 → A
abbrev System (R : Type) [CommRing R] := Full (MvPolynomial (Fin 12) R)
abbrev Zeros (q : System R) := {z : Full R // ∀ i, eval z (q i)=0}
def front {A : Type} (x : Full A) : Column A := x ∘ Fin.castSucc

structure Face (f : R →+* K) (q : System R) (D : Data) (b : ℕ → K) (k : ℕ) (t : K) : Prop where
  head : ∀ i : Fin 11, MvPolynomial.map f (q i.castSucc)=rename Fin.castSucc (initial b (D.row i))
  last : MvPolynomial.map f (q 11) = X 11^k * X 10^2 * X 4 - C (t^2)
  positive : 0<k
  nonzero : t≠0

namespace Face
variable {f : R →+* K} {q : System R} {D : Data} {b : ℕ → K} {k : ℕ} {t : K}
    (h : Face f q D b k t)
include h

theorem read_head {A : Type} [CommRing A] [Algebra ℚ A] (g : K →+* A) (a : Full A)
    (i : Fin 11) :
    eval₂Hom (g.comp f) a (q i.castSucc) =
      evalR 42 (pack (g ∘ b) (front a)) (D.row i) := by
  rw [←eval₂Hom_map_hom,h.head i,eval₂Hom_rename,initial_eval]
  rfl

theorem read_last {A : Type} [CommRing A] (g : K →+* A) (a : Full A) :
    eval₂Hom (g.comp f) a (q 11) = a 11^k*a 10^2*a 4-g (t^2) := by
  rw [←eval₂Hom_map_hom,h.last]
  simp only [map_mul,map_pow,map_sub,eval₂Hom_X',eval₂Hom_C]

theorem rows (x : Zeros q) : D.rows (pack b (front (f ∘ x.val))) := by
  intro i
  have e := h.read_head (RingHom.id K) (f ∘ x.val) i
  change eval₂Hom f (f ∘ x.val) (q i.castSucc) =
    evalR 42 (pack b (front (f ∘ x.val))) (D.row i) at e
  rw [←e,←reduce_eval,x.property,map_zero]

theorem parameter_eq (x : Zeros q) : f (x.val 11)^k*f (x.val 10)^2*f (x.val 4)=t^2 := by
  have e := h.read_last (RingHom.id K) (f ∘ x.val)
  change eval₂Hom f (f ∘ x.val) (q 11) =
    f (x.val 11)^k*f (x.val 10)^2*f (x.val 4)-t^2 at e
  rw [←reduce_eval,x.property,map_zero] at e
  exact sub_eq_zero.mp e.symm

theorem units (x : Zeros q) : f (x.val 11) ≠ 0 ∧ f (x.val 10) ≠ 0 ∧ f (x.val 4) ≠ 0 := by
  have e := h.parameter_eq x
  have t2 := pow_ne_zero 2 h.nonzero
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [z,zero_pow h.positive.ne',zero_mul,zero_mul] at e
    exact t2 e.symm
  · intro z
    rw [z,zero_pow (by decide : 2≠0),mul_zero,zero_mul] at e
    exact t2 e.symm
  · intro z
    rw [z,mul_zero] at e
    exact t2 e.symm

theorem rigidity (x : Zeros q) (valid : D.valid (DualNumber K))
    (rigid : Rigid D b (front (f ∘ x.val))) (v : Full K)
    (hv : ∀ i, eval₂Hom (scalar f) (along (f ∘ x.val) v) (q i)=0) : v=0 := by
  let a := front (f ∘ x.val)
  have key (u : Full K) (i : Fin 11) :
      eval₂Hom (scalar f) (along (f ∘ x.val) u) (q i.castSucc) =
        evalR 42 (test b a (front u)) (D.row i) :=
    h.read_head (algebraMap K (DualNumber K)) _ _
  have hz : D.rows (test b a 0) := by
    intro i
    change evalR 42 (test b a (front 0)) (D.row i)=0
    rw [←key,expansion,←reduce_eval,x.property,map_zero]
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    rfl
  have vp : front v=0 := test_injective D b a valid rigid hz _
    (fun i => (key v i).symm.trans (hv i.castSucc))
  have v10 : v 10=0 := congrFun vp 10
  have v4 : v 4=0 := congrFun vp 4
  have last := h.read_last (algebraMap K (DualNumber K)) (along (f ∘ x.val) v)
  have eq : (along (f ∘ x.val) v 11)^k*(along (f ∘ x.val) v 10)^2*
      along (f ∘ x.val) v 4=algebraMap K (DualNumber K) (t^2) :=
    sub_eq_zero.mp (last.symm.trans (hv 11))
  obtain ⟨a11,a10,a4⟩ := h.units x
  let A := algebraMap K (DualNumber K)
  have e10 : along (f ∘ x.val) v 10=A (f (x.val 10)) := by rw [along,v10];rfl
  have e4 : along (f ∘ x.val) v 4=A (f (x.val 4)) := by rw [along,v4];rfl
  have equ : (along (f ∘ x.val) v 11)^k=A (f (x.val 11)^k) := by
    have u4 := (isUnit_iff_ne_zero.mpr a4).map A
    have u10 := ((isUnit_iff_ne_zero.mpr a10).map A).pow 2
    apply u10.mul_left_inj.mp
    apply u4.mul_left_inj.mp
    rw [e10,e4] at eq
    rw [eq,←map_pow A,←map_mul A,←map_mul A,h.parameter_eq]
  have lin := congrArg TrivSqZeroExt.snd equ
  rw [snd_pow] at lin
  change k • (f (x.val 11))^k.pred • v 11=0 at lin
  rw [smul_eq_mul,nsmul_eq_mul] at lin
  have hcast : (k:K)≠0 := Nat.cast_ne_zero.mpr h.positive.ne'
  have v11 : v 11=0 := by
    by_contra ne
    exact (mul_ne_zero hcast (mul_ne_zero (pow_ne_zero _ a11) ne)) lin
  funext i
  exact Fin.lastCases v11 (fun j => congrFun vp j) i

theorem separate (reflect : ∀ r : R, f r≠0 → IsUnit r)
    (valid : D.valid (DualNumber K)) (x y : Zeros q)
    (rigid : Rigid D b (front (f ∘ x.val))) (eq : f ∘ x.val=f ∘ y.val) : x=y :=
  Subtype.ext (unique_by_dual f reflect q x.property y.property eq (h.rigidity x valid rigid))

#print axioms rows
#print axioms parameter_eq
#print axioms rigidity
#print axioms separate
end Face
end
end MF25.ReflectionSixthPacket.Lift

/-! A finite bound on *all* local-ring roots of either chart at fixed
parameter. The residue of the unit part of Z must be retained: the eleven
leading coordinates alone do not distinguish all physical lifts. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution
open Polynomial (nthRootsFinset mem_nthRootsFinset)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
variable {K R : Type} [Field K] [CharZero K] [CommRing R]

def scaleValue {D : Data} {b : ℕ → K} (x : OpenSolutions D b) (t : K) :=
  t^2 / (x.val.val 13 ^ 2 * x.val.val 4)

abbrev Token (D : Data) (b : ℕ → K) (k : ℕ) (t : K) :=
  Σ x : OpenSolutions D b, ↥(nthRootsFinset k (scaleValue x t))

structure SimpleTable (D : Data) (b : ℕ → K) : Prop where
  valid : D.valid (DualNumber K)
  count : Nat.card (OpenSolutions D b)=2
  nonzero : ∀ x : OpenSolutions D b, x.val.val 4≠0
  rigid : ∀ x : Column K, D.rows (pack b x) → x 10≠0 → Rigid D b x

theorem first_simple_table (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos)) :
    SimpleTable First.table b := by
  refine ⟨First.table_valid _,first_leading_count b hb,?_,fun _ h hw =>
    (first_ready b hb _ h hw).2.2⟩
  rintro ⟨⟨x,hf,h⟩,hw⟩
  have hx : First.table.rows (pack b (take x)) := by rw [pack_take hf];exact h
  exact (first_ready b hb _ hx hw).2.1

theorem inner_units (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (x : Deep.table.Solutions b) : x.val 13≠0 ∧ x.val 4≠0 := by
  have hx : Deep.table.rows (pack b (take x.val)) := by
    rw [pack_take x.property.1]
    exact x.property.2
  obtain ⟨_,hw,hV,_⟩ := deep_ready b hb _ hx
  exact ⟨hw,hV⟩

theorem deep_simple_table (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos)) :
    SimpleTable Deep.table b := by
  let e : OpenSolutions Deep.table b ≃ Deep.table.Solutions b :=
    ⟨Subtype.val,fun x => ⟨x,(inner_units b hb x).1⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨Deep.table_valid _,(Nat.card_congr e).trans (deep_leading_count b hb),
    fun x => (inner_units b hb x.val).2,fun _ hx _ => (deep_ready b hb _ hx).2.2.2⟩

theorem token_count [IsAlgClosed K] {D : Data} {b : ℕ → K} {k : ℕ} {t : K}
    (T : SimpleTable D b) (positive : 0<k) (ht : t≠0) : Nat.card (Token D b k t)=2*k := by
  classical
  let _ : Finite (OpenSolutions D b) := Nat.finite_of_card_ne_zero (by rw [T.count];decide)
  let _ : Fintype (OpenSolutions D b) := Fintype.ofFinite _
  have hc : Fintype.card (OpenSolutions D b)=2 := by rw [←Nat.card_eq_fintype_card,T.count]
  have bound (x : OpenSolutions D b) : Fintype.card ↥(nthRootsFinset k (scaleValue x t)) = k := by
    rw [Fintype.card_coe]
    exact distinct_roots _ positive _ (div_ne_zero (pow_ne_zero 2 ht)
      (mul_ne_zero (pow_ne_zero 2 x.property) (T.nonzero x)))
  unfold Token
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [bound]
  simp [hc]

namespace Face
variable {f : R →+* K} {q : System R} {D : Data} {b : ℕ → K} {k : ℕ} {t : K}
    (h : Face f q D b k t)

def leading (x : Zeros q) : OpenSolutions D b :=
  ⟨⟨pack b (front (f ∘ x.val)),pack_fixed _ _,h.rows x⟩,(h.units x).2.1⟩

def label (x : Zeros q) : Token D b k t := by
  obtain ⟨_,hw,hV⟩ := h.units x
  refine ⟨h.leading x,f (x.val 11),(mem_nthRootsFinset h.positive _).mpr ?_⟩
  change f (x.val 11)^k=t^2/(f (x.val 10)^2*f (x.val 4))
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hw) hV),←mul_assoc,h.parameter_eq]

theorem label_injective (T : SimpleTable D b) (reflect : ∀ r : R, f r≠0 → IsUnit r) :
    Function.Injective h.label := by
  intro x y same
  have eq : take (pack b (front (f ∘ x.val))) = take (pack b (front (f ∘ y.val))) :=
    congrArg (fun z : Token D b k t => take z.1.val.val) same
  rw [take_pack,take_pack] at eq
  have u : f (x.val 11)=f (y.val 11) := congrArg (fun z : Token D b k t => z.2.val) same
  apply h.separate reflect T.valid x y (T.rigid _ (h.rows x) (h.units x).2.1)
  funext i
  exact Fin.lastCases u (fun j => congrFun eq j) i

include h in
theorem at_most [IsAlgClosed K] (T : SimpleTable D b)
    (reflect : ∀ r : R, f r≠0 → IsUnit r) :
    Finite (Zeros q) ∧ Nat.card (Zeros q) ≤ 2*k := by
  have e := token_count T h.positive h.nonzero
  let _ : Finite (Token D b k t) := Nat.finite_of_card_ne_zero (by
    rw [e];exact (mul_pos (by decide) h.positive).ne')
  exact ⟨Finite.of_injective _ (h.label_injective T reflect),
    (Nat.card_le_card_of_injective _ (h.label_injective T reflect)).trans_eq e⟩

#print axioms label_injective
#print axioms at_most
end Face
#print axioms first_simple_table
#print axioms deep_simple_table
#print axioms token_count
end
end MF25.ReflectionSixthPacket.Lift
