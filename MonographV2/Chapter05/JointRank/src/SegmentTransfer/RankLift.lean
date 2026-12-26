import SegmentTransfer.AlgebraCore

/-!
Finite interpolation and separated output intervals. A single column can
contribute at several starts. Row scaling precedes specialization at zero.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift

open Polynomial Circuit

noncomputable section
abbrev AB := Fin 2 → ℝ

/-- Polynomial dependence on two real parameters, including functions with
values in the infinite-dimensional space of register polynomials. -/
inductive Dep {E : Type*} [AddCommGroup E] [Module ℝ E] : (AB → E) → Prop
  | const (a : E) : Dep (fun _ => a)
  | add {f g : AB → E} : Dep f → Dep g → Dep (fun x => f x + g x)
  | var (i : Fin 2) {f : AB → E} : Dep f → Dep (fun x => x i • f x)

namespace Dep
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {f g : AB → E}

lemma congr {p : AB → E} (h : Dep p) (he : ∀ x, p x = f x) : Dep f :=
  funext he ▸ h

lemma apply_linear (h : Dep f) (L : E → F)
    (ha : ∀ x y, L (x + y) = L x + L y)
    (hs : ∀ (r : ℝ) x, L (r • x) = r • L x) :
    Dep (fun x => L (f x)) := by
  induction h with
  | const a => exact .const _
  | add _ _ if' ig => exact (if'.add ig).congr fun x => (ha _ _).symm
  | var i _ ih => exact (ih.var i).congr fun x => (hs _ _).symm

lemma lin (h : Dep f) (L : E →ₗ[ℝ] F) : Dep (fun x => L (f x)) :=
  h.apply_linear L (map_add L) (map_smul L)

lemma sum {ι : Type*} (s : Finset ι) {p : AB → ι → E}
    (h : ∀ j ∈ s, Dep (fun x => p x j)) : Dep (fun x => ∑ j ∈ s, p x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma mul {R : Type*} [CommRing R] [Algebra ℝ R] {f g : AB → R}
    (hf : Dep f) (hg : Dep g) : Dep (fun x => f x * g x) := by
  induction hf with
  | const a => exact hg.apply_linear (a * ·) (mul_add _) (fun _ _ => mul_smul_comm _ _ _)
  | add _ _ h1 h2 => exact (h1.add h2).congr fun x => (add_mul _ _ _).symm
  | var i _ ih => exact (ih.var i).congr fun x => (smul_mul_assoc _ _ _).symm

lemma scalar (i : Fin 2) : Dep (fun x => x i) :=
  ((Dep.const (1 : ℝ)).var i).congr fun x => by simp

lemma sub (hf : Dep f) (hg : Dep g) : Dep (fun x => f x - g x) :=
  (hf.add (hg.apply_linear Neg.neg neg_add (fun _ _ => (smul_neg _ _).symm))).congr
    fun _ => (sub_eq_add_neg _ _).symm

lemma repr {p : AB → ℝ} (h : Dep p) :
    ∃ P : MvPolynomial (Fin 2) ℝ, ∀ x, MvPolynomial.eval x P = p x := by
  induction h with
  | const a => exact ⟨MvPolynomial.C a, fun x => MvPolynomial.eval_C a⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨P,hP⟩ := ih1
    obtain ⟨Q,hQ⟩ := ih2
    exact ⟨P + Q, fun x => by rw [map_add, hP, hQ]⟩
  | var i _ ih =>
    obtain ⟨P,hP⟩ := ih
    exact ⟨MvPolynomial.X i * P, fun x => by rw [map_mul, MvPolynomial.eval_X, hP]; rfl⟩

lemma cnst {R : Type*} [CommRing R] [Algebra ℝ R] {p : AB → R}
    (h : Dep p) : Dep (fun x => C (p x)) :=
  h.apply_linear C (map_add C) (fun _ _ => by simp)

lemma tangent_coeff {σ : Type*} [Fintype σ] {p : AB → (Param σ)[X]} (h : Dep p)
    (v : Point σ) (d : ℕ) : Dep (fun x => (tangent (p x) v).coeff d) := by
  refine h.apply_linear (fun P => (tangent P v).coeff d) ?_ ?_
  · intro a b; rw [tangent_add, coeff_add]
  · intro r a
    simp only [coeff_tangent, AddMonoidAlgebra.coeff_smul_apply, slope_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

end Dep

lemma tangent_sum_dir {σ ι : Type*} [Fintype σ] (p : (Param σ)[X])
    (s : Finset ι) (v : ι → Point σ) :
    tangent p (∑ j ∈ s, v j) = ∑ j ∈ s, tangent p (v j) := by
  ext d
  simp only [coeff_tangent, finsetSum_coeff, map_sum]

lemma tangent_smul_dir {σ : Type*} [Fintype σ] (p : (Param σ)[X])
    (r : ℝ) (v : Point σ) : tangent p (r • v) = r • tangent p v := by
  ext d
  simp only [coeff_tangent, AddMonoidAlgebra.coeff_smul_apply, map_smul]

lemma tangent_add_dir {σ : Type*} [Fintype σ] (p : (Param σ)[X])
    (v u : Point σ) : tangent p (v + u) = tangent p v + tangent p u := by
  ext d
  simp only [coeff_tangent, coeff_add, map_add]

lemma tangent_zero_dir {σ : Type*} [Fintype σ] (p : (Param σ)[X]) :
    tangent p 0 = 0 := by ext d; simp [coeff_tangent]

/-- A full-rank test at one point persists away from the zeros of a single
nonzero polynomial. Columns are allowed to live in a proper linear subspace. -/
lemma generic_surjection {ι σ : Type*} [Fintype ι] [Fintype σ]
    (p : AB → ι → (Param σ)[X]) (d : ι → ℕ)
    (hp : ∀ j, Dep (fun x => p x j)) (S : Submodule ℝ (Point σ))
    (a : AB)
    (hs : ∀ y : ι → ℝ, ∃ v ∈ S, ∀ j, (tangent (p a j) v).coeff (d j) = y j) :
    ∃ P : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval a P ≠ 0 ∧
      ∀ x, MvPolynomial.eval x P ≠ 0 →
        ∀ y : ι → ℝ, ∃ v ∈ S, ∀ j, (tangent (p x j) v).coeff (d j) = y j := by
  classical
  choose v hv he using fun k : ι => hs (fun j => if j = k then 1 else 0)
  choose f hf using fun j k : ι => ((hp j).tangent_coeff (v k) (d j)).repr
  let M : Matrix ι ι (MvPolynomial (Fin 2) ℝ) := Matrix.of f
  have hM : M.map (MvPolynomial.eval a) = 1 := by
    ext j k
    simp only [M, Matrix.map_apply, Matrix.of_apply, hf, he, Matrix.one_apply]
  refine ⟨M.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    change (M.map (MvPolynomial.eval a)).det ≠ 0
    rw [hM, Matrix.det_one]; exact one_ne_zero
  intro x hx y
  let T := M.map (MvPolynomial.eval x)
  have hT : IsUnit T.det := by rw [isUnit_iff_ne_zero]; rwa [RingHom.map_det] at hx
  let c := T⁻¹.mulVec y
  have hsol : T.mulVec c = y := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
  refine ⟨∑ k, c k • v k, Submodule.sum_mem S (fun k _ => S.smul_mem _ (hv k)), fun j => ?_⟩
  rw [tangent_sum_dir, finsetSum_coeff, ← congrFun hsol j]
  simp only [Matrix.mulVec, dotProduct, T, M, Matrix.map_apply, Matrix.of_apply, hf,
    tangent_smul_dir, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_comm]

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
