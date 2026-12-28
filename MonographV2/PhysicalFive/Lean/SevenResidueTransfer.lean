import SevenResidueRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Specialization at the chosen prime over the original crossing root.
The reduction calculus follows the local FiveReduction construction. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 700000

def y₀ : ℝ := Classical.choose phi_unique
theorem basic : Phi y₀ = 0 := (Classical.choose_spec phi_unique).2.1
def Q : Ideal O := Classical.choose (reduce_gen basic)
instance : Q.IsMaximal := (Classical.choose_spec (reduce_gen basic)).1
abbrev E := O ⧸ Q
noncomputable instance : Field E := Ideal.Quotient.field _
abbrev rho : O →+* E := Ideal.Quotient.mk Q
instance : CharP E 421 := by
  apply (CharP.charP_iff_prime_eq_zero (R:=E) prime421).2
  have h : rho 421 = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Classical.choose_spec (reduce_gen basic)).2.1
  rw [map_ofNat] at h
  exact_mod_cast h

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
lemma Red.of_nat (n : ℕ) : Red (n:ℝ) (n:E) := by simpa using Red.of_int (n:ℤ)

noncomputable def embed : K →+* E := ZMod.castHom (by rfl : 421 ∣ 421) E
def FRed (x : ℝ) (u : K) : Prop := Red x (embed u)
lemma FRed.of_nat (n : ℕ) : FRed (n:ℝ) (n:K) := by simpa [FRed] using Red.of_nat n
lemma FRed.add {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) : FRed (x+y) (a+b) := by simpa [FRed] using (Red.add h k)
lemma FRed.neg {x : ℝ} {a : K} (h:FRed x a) : FRed (-x) (-a) := by simpa [FRed] using (Red.neg h)
lemma FRed.mul {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) : FRed (x*y) (a*b) := by simpa [FRed] using (Red.mul h k)
lemma FRed.div {x y : ℝ} {a b : K} (h:FRed x a) (k:FRed y b) (hn:b≠0) : FRed (x/y) (a/b) := by
 have d : embed b≠0 := by simpa using embed.injective.ne hn
 simpa [FRed] using (Red.div h k d)
lemma FRed.pow {x : ℝ} {a : K} (h:FRed x a) (n : ℕ) : FRed (x^n) (a^n) := by simpa [FRed] using (Red.pow h n)
theorem FRed.det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) K}
 (h : ∀ i j,FRed (A i j) (B i j)) (hn : B.det≠0) : A.det≠0 := by
 apply determinant_nonzero (B:=embed.mapMatrix B) h
 rw [←RingHom.map_det]; simpa using embed.injective.ne hn


lemma FRed.sub {x y : ℝ} {a b : K} (h : FRed x a) (k : FRed y b) : FRed (x-y) (a-b) := by
  simpa [FRed] using (Red.sub h k)
lemma FRed.inv {x : ℝ} {a : K} (h : FRed x a) (ha : a ≠ 0) : FRed x⁻¹ a⁻¹ := by
  have d : embed a ≠ 0 := by simpa using embed.injective.ne ha
  simpa [FRed] using Red.inv h d

theorem FRed.root {y : ℝ} (hp : Phi y = 0) : FRed y 359 := by
  have hy : y = y₀ := (Classical.choose_spec phi_unique).2.2 y hp
  subst y
  have h : rho (gen basic) = 328 := by
    have he : rho (gen basic - 328) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Classical.choose_spec (reduce_gen basic)).2.2
    rw [map_sub,map_ofNat] at he
    exact sub_eq_zero.mp he
  have hg : FRed (68474599*y₀) 328 := by
    unfold FRed
    rw [map_ofNat,← h]
    exact Red.of_intg (gen basic)
  have hq : FRed (68474599*y₀/68474599) (328/68474599) :=
    hg.div (FRed.of_nat 68474599) (by decide)
  rw [show (328/68474599:K) = 359 by apply (div_eq_iff (by decide : (68474599:K) ≠ 0)).mpr; decide +kernel] at hq
  convert hq using 1
  ring

theorem FRed.nonzero {x : ℝ} {a : K} (hx : FRed x a) (ha : a ≠ 0) : x ≠ 0 := by
  intro h
  subst x
  exact ha (embed.injective ((Red.zero_right hx).trans (map_zero embed).symm))

#print axioms FRed.det
#print axioms FRed.root
#print axioms FRed.nonzero
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
