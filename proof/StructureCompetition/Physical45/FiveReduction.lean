module
public import StructureCompetition.Physical45.FiveRawDerivative
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Polynomial MvPolynomial
noncomputable section
abbrev O := integralClosure ℤ ℝ
theorem prime2917 : Nat.Prime 2917 := by norm_num
instance : Fact (Nat.Prime 2917) := ⟨prime2917⟩
def primeZ : Ideal ℤ := RingHom.ker (Int.castRingHom (ZMod 2917))
instance : primeZ.IsMaximal := RingHom.ker_isMaximal_of_surjective _ ZMod.intCast_surjective
theorem reduction_exists :
 ∃ Q : Ideal O,Q.IsMaximal ∧ Q.under ℤ = primeZ := by
 apply Ideal.exists_ideal_over_maximal_of_isIntegral
 have h : Function.Injective (algebraMap ℤ O) := by
   intro x y h; exact_mod_cast (congrArg (fun t:O => (t:ℝ)) h)
 rw [(RingHom.injective_iff_ker_eq_bot _).mp h];exact bot_le
noncomputable def Q : Ideal O := Classical.choose reduction_exists
instance : Q.IsMaximal := (Classical.choose_spec reduction_exists).1
abbrev E := O ⧸ Q
noncomputable instance : Field E := Ideal.Quotient.field _
abbrev rho : O →+* E := Ideal.Quotient.mk Q
instance : CharP E 2917 := by
 apply (CharP.charP_iff_prime_eq_zero (R:=E) prime2917).2
 have h : (2917:ℤ)∈Q.under ℤ := by
   rw [show Q.under ℤ=primeZ from (Classical.choose_spec reduction_exists).2]
   change ((2917:ℤ):ZMod 2917)=0
   decide
 have hr := (Ideal.Quotient.eq_zero_iff_mem).mpr ((Ideal.mem_under (A:=ℤ) (P:=Q)).mp h)
 change rho (((2917:ℤ):O))=0 at hr
 rw [map_intCast] at hr
 exact_mod_cast hr

/-- Reduction relation for real algebraic integers and quotients whose
denominator is nonzero in this *single* residue field. All roots thus use
one place of reduction, never separately selected residue embeddings. -/
def Red (x : ℝ) (u : E) : Prop := ∃ a b : O, rho b ≠ 0 ∧
 x*(b:ℝ)=(a:ℝ) ∧ u*rho b=rho a
lemma Red.of_int (n : ℤ) : Red (n:ℝ) (n:E) := by
 refine ⟨n,1,by simp,?_,?_⟩ <;> simp
lemma Red.of_intg (a : O) : Red (a:ℝ) (rho a) := ⟨a,1,by simp,by simp,by simp⟩
lemma Red.zero_right {u : E} (h : Red 0 u) : u=0 := by
 obtain ⟨a,b,hn,h0,hu⟩:=h
 have e : a=0 := Subtype.ext (by simpa using h0.symm)
 rw [e,map_zero] at hu; exact (mul_eq_zero.mp hu).resolve_right hn
lemma Red.add {x y : ℝ} {u v : E} (h : Red x u) (k : Red y v) : Red (x+y) (u+v) := by
 obtain ⟨a,b,hb,hx,hu⟩:=h;obtain ⟨c,d,hd,hy,hv⟩:=k
 refine ⟨a*d+c*b,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
 · change (x+y)*((b:ℝ)*d) = (a:ℝ)*d+c*b; rw [←hx,←hy];ring
 · simp only [map_mul,map_add];rw [←hu,←hv];ring
lemma Red.neg {x : ℝ} {u : E} (h : Red x u) : Red (-x) (-u) := by
 obtain ⟨a,b,hb,hx,hu⟩:=h;refine ⟨-a,b,hb,?_,?_⟩
 · change -x*(b:ℝ) = -(a:ℝ);rw [←hx];ring
 · rw [map_neg,←hu];ring
lemma Red.mul {x y : ℝ} {u v : E} (h : Red x u) (k : Red y v) : Red (x*y) (u*v) := by
 obtain ⟨a,b,hb,hx,hu⟩:=h;obtain ⟨c,d,hd,hy,hv⟩:=k
 refine ⟨a*c,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
 · change x*y*((b:ℝ)*d)=(a:ℝ)*c;rw [←hx,←hy];ring
 · simp only [map_mul];rw [←hu,←hv];ring
lemma Red.inv {x : ℝ} {u : E} (h : Red x u) (hn : u≠0) : Red x⁻¹ u⁻¹ := by
 have nx : x≠0 := by intro hx; exact hn ((hx ▸ h : Red 0 u).zero_right)
 obtain ⟨a,b,hb,hx,hu⟩:=h
 exact ⟨b,a,hu ▸ mul_ne_zero hn hb,by rw [←hx,inv_mul_cancel_left₀ nx],by rw [←hu,inv_mul_cancel_left₀ hn]⟩
lemma Red.sub {x y : ℝ} {u v : E} (h : Red x u) (k : Red y v) : Red (x-y) (u-v) := by simpa [sub_eq_add_neg] using h.add k.neg
lemma Red.pow {x : ℝ} {u : E} (h : Red x u) (n : ℕ) : Red (x^n) (u^n) := by
 induction n with
 | zero => simpa using Red.of_int 1
 | succ n ih => simpa [pow_succ] using ih.mul h
lemma Red.div {x y : ℝ} {u v : E} (h : Red x u) (k : Red y v) (hn : v ≠ 0) : Red (x/y) (u/v) := by simpa [div_eq_mul_inv] using h.mul (k.inv hn)
def graph : Subring (ℝ × E) where
 carrier := {r | Red r.1 r.2}
 add_mem' := fun a b=>a.add b
 mul_mem' := fun a b=>a.mul b
 neg_mem' := fun a=>a.neg
 one_mem' := by simpa using Red.of_int 1
 zero_mem' := by simpa using Red.of_int 0
lemma determinant_nonzero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) E}
 (h : ∀ i j, Red (A i j) (B i j)) (hb : B.det≠0) : A.det≠0 := by
 let C : Matrix (Fin n) (Fin n) graph := fun i j=>⟨(A i j,B i j),h i j⟩
 let f := (RingHom.fst ℝ E).comp graph.subtype
 let g := (RingHom.snd ℝ E).comp graph.subtype
 have fa : f.mapMatrix C=A := rfl
 have fb : g.mapMatrix C=B := rfl
 have hc := C.det.property
 change Red (f C.det) (g C.det) at hc
 rw [RingHom.map_det,RingHom.map_det,fa,fb] at hc
 intro e;exact hb ((e ▸ hc : Red 0 B.det).zero_right)
#print axioms reduction_exists
#print axioms determinant_nonzero
end
end StructureCompetition.Physical45.Radial.FiveReduction
