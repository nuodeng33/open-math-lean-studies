import OrbitRuns
import StructureCompetition.PrefixFamilies.Thin

/-! Count real polynomial parameters before taking the exact-degree image. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace Upper
abbrev Family (ι : Type) := (MvPolynomial ι ℝ)[X]

def parametrized (k : ℕ) (P : ℝ[X] → Prop) : Prop :=
  ∃ F : Family (Fin k), ∀ p, P p → ∃ x, F.map (MvPolynomial.eval x) = p

variable {m n k r : ℕ} {ι κ : Type} {P Q : ℝ[X] → Prop}

def repack (i : ι → κ) (f : Family ι) : Family κ :=
  f.map (MvPolynomial.rename i).toRingHom

theorem repack_eval (i : ι → κ) (f : Family ι) (x : κ → ℝ) :
    (repack i f).map (MvPolynomial.eval x) = f.map (MvPolynomial.eval (x ∘ i)) := by
  ext j
  rw [repack,coeff_map,coeff_map,coeff_map]
  exact MvPolynomial.eval_rename i x _

theorem packed [Fintype ι] (c : Fintype.card ι = k) (f : Family ι)
    (h : ∀ p, P p → ∃ x, f.map (MvPolynomial.eval x) = p) : parametrized k P := by
  let e := Fintype.equivFinOfCardEq c
  refine ⟨repack e f,?_⟩
  intro p hp
  obtain ⟨x,hx⟩ := h p hp
  refine ⟨x ∘ e.symm,?_⟩
  rw [repack_eval,Function.comp_assoc,e.symm_comp_self,Function.comp_id,hx]

theorem thin (h : parametrized k P) (size : k ≤ r)
    {T : Set (VectorAt r)} (sub : ∀ y ∈ T, ∃ p, P p ∧ vector r p = y) :
    smallImage T := by
  obtain ⟨f,hf⟩ := h
  let u : CoeffFamily k (r+1) := fun i => f.coeff i.val
  apply (dependent_range u (by omega)).mono
  intro y hy
  obtain ⟨p,hp,rfl⟩ := sub y hy
  obtain ⟨x,rfl⟩ := hf p hp
  refine ⟨x,?_⟩
  funext i
  exact (coeff_map (MvPolynomial.eval x) i.val).symm

def append (P Q : ℝ[X] → Prop) (Y : ℝ[X]) : Prop :=
  ∃ (M N : ℝ[X]), P M ∧ Q N ∧ Y = M^2-N^2

def scaledAdd (P Q : ℝ[X] → Prop) (Y : ℝ[X]) : Prop :=
  ∃ (a : ℝ) (f g : ℝ[X]), P f ∧ Q g ∧ Y = C a*f+g

def changeInput (P : ℝ[X] → Prop) (Y : ℝ[X]) : Prop :=
  ∃ (p : ℝ[X]) (a b : ℝ), P p ∧ Y = p.comp (C a*X+C b)

def shiftInput (P : ℝ[X] → Prop) (Y : ℝ[X]) : Prop :=
  ∃ (p : ℝ[X]) (b : ℝ), P p ∧ Y = p.comp (X+C b)

theorem parametrized.squares (h : parametrized m P) (g : parametrized n Q) :
    parametrized (m+n) (append P Q) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := g
  let F : Family (Fin m ⊕ Fin n) := (repack Sum.inl A)^2 - (repack Sum.inr B)^2
  apply packed (by simp) F
  rintro _ ⟨u,v,hu,hv,rfl⟩
  obtain ⟨x,hx⟩ := ha u hu
  obtain ⟨y,hy⟩ := hb v hv
  refine ⟨Sum.elim x y,?_⟩
  unfold F
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,
    repack_eval,repack_eval]
  exact congrArg₂ (fun p q : ℝ[X] => p^2-q^2) hx hy

theorem parametrized.readout (h : parametrized m P) (g : parametrized n Q) :
    parametrized (m+n+1) (scaledAdd P Q) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := g
  let F : Family ((Fin m ⊕ Fin n) ⊕ Unit) :=
    C (MvPolynomial.X (.inr ())) * repack (Sum.inl ∘ Sum.inl) A +
    repack (Sum.inl ∘ Sum.inr) B
  apply packed (by simp) F
  rintro _ ⟨a,u,v,hu,hv,rfl⟩
  obtain ⟨x,hx⟩ := ha u hu
  obtain ⟨y,hy⟩ := hb v hv
  refine ⟨Sum.elim (Sum.elim x y) (fun _ => a),?_⟩
  unfold F
  rw [Polynomial.map_add,Polynomial.map_mul,map_C,MvPolynomial.eval_X,repack_eval,repack_eval]
  exact congrArg₂ (fun p q : ℝ[X] => C a*p+q) hx hy

theorem parametrized.affine (h : parametrized m P) :
    parametrized (m+2) (changeInput P) := by
  obtain ⟨A,ha⟩ := h
  let F : Family (Fin m ⊕ Fin 2) :=
    (repack Sum.inl A).comp (C (MvPolynomial.X (.inr 0))*X+C (MvPolynomial.X (.inr 1)))
  apply packed (by simp) F
  rintro _ ⟨u,a,b,hu,rfl⟩
  obtain ⟨x,hx⟩ := ha u hu
  refine ⟨Sum.elim x ![a,b],?_⟩
  unfold F
  rw [Polynomial.map_comp,repack_eval,Polynomial.map_add,Polynomial.map_mul,map_C,
    map_X,map_C,MvPolynomial.eval_X,MvPolynomial.eval_X]
  exact congrArg (fun p : ℝ[X] => p.comp (C a*X+C b)) hx

theorem parametrized.translate (h : parametrized m P) :
    parametrized (m+1) (shiftInput P) := by
  obtain ⟨A,ha⟩ := h
  let F : Family (Fin m ⊕ Unit) :=
    (repack Sum.inl A).comp (X+C (MvPolynomial.X (.inr ())))
  apply packed (by simp) F
  rintro _ ⟨u,b,hu,rfl⟩
  obtain ⟨x,hx⟩ := ha u hu
  refine ⟨Sum.elim x (fun _ => b),?_⟩
  unfold F
  rw [Polynomial.map_comp,repack_eval,Polynomial.map_add,map_X,map_C,MvPolynomial.eval_X]
  exact congrArg (fun p : ℝ[X] => p.comp (X+C b)) hx

#print axioms thin
#print axioms parametrized.squares
#print axioms parametrized.readout
#print axioms parametrized.affine
#print axioms parametrized.translate
end Upper

end
end MF25.FullOrbit
