module

public import RegularGraph
public import PhysicalBorderSequence

@[expose] public section

/-! The analytic implicit graph of the actual finite distant-site equations
in IE28 §2, before the separate confluent leading-coefficient computation. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_prod_coeff {J : Type*} (s : Finset J) (p : J → E → ℝ[X])
    (x₀ : E) (hp : ∀ i ∈ s, ∀ k, ContDiffAt ℝ ω (fun y => (p i y).coeff k) x₀) (k : ℕ) :
    ContDiffAt ℝ ω (fun y => ((∏ i ∈ s, p i y)).coeff k) x₀ := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa only [Finset.prod_empty] using
      (contDiffAt_const : ContDiffAt ℝ ω (fun _ : E => (1 : ℝ[X]).coeff k) x₀)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply ContDiffAt.sum
    intro a _
    exact (hp i (Finset.mem_insert_self _ _) a.1).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)) a.2)

theorem local_plusCoefficient (A : E → Matrix ι ι ℝ)
    (x₀ : E) (hA : ∀ i k, ContDiffAt ℝ ω (fun x => A x i k) x₀) (j : ℕ) :
    ContDiffAt ℝ ω (fun x => plusCoefficient (A x) j) x₀ := by
  classical
  simp only [plusCoefficient, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply ContDiffAt.sum
  intro σ _
  simp only [Polynomial.coeff_smul]
  simp only [Units.smul_def, zsmul_eq_mul]
  apply ContDiffAt.mul contDiffAt_const
  apply local_prod_coeff
  intro i _ k
  rw [show (fun x : E =>
      ((1 + (X : ℝ[X]) • polyLift (A x)) (σ i) i).coeff k) =
      fun x => (((1 : Matrix ι ι ℝ[X]) (σ i) i) +
        X * Polynomial.C (A x (σ i) i)).coeff k from rfl]
  cases k with
  | zero => simpa only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero] using
      (contDiffAt_const : ContDiffAt ℝ ω (fun _ : E => ((1 : Matrix ι ι ℝ[X]) (σ i) i).coeff 0) x₀)
  | succ k =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul]
    apply ContDiffAt.add contDiffAt_const
    by_cases hk : k = 0
    · simpa only [Polynomial.coeff_C, hk, if_true] using
        (hA (σ i) i)
    · simpa [Polynomial.coeff_C, hk] using (contDiffAt_const : ContDiffAt ℝ ω (fun _ : E => (0 : ℝ)) x₀)

/-- Parameters (old entries after the first normalized one, (inverse
separation, rescaled appended entry)). -/
abbrev BorderParams (n : ℕ) := (Fin n → ℝ) × (ℝ × ℝ)

def actualBorderMatrix {n : ℕ} (c : Fin (n+1) → ℝ) (z : BorderParams n) :
    Matrix (Fin (n+1) ⊕ Unit) (Fin (n+1) ⊕ Unit) ℝ :=
  diagonal (distantWeights (Fin.cons 1 z.1) z.2.2) * distantBlock (ordinaryL c) c 0 z.2.1

def actualBorderEq {n : ℕ} (c : Fin (n+1) → ℝ) (z : BorderParams n) (j : Fin n) : ℝ :=
  plusCoefficient (actualBorderMatrix c z) (j.val+1)

theorem local_actualBorderMatrix {n : ℕ} (c : Fin (n+1) → ℝ) (d : Fin n → ℝ)
    (b : ℝ) (i j : Fin (n+1) ⊕ Unit) :
    ContDiffAt ℝ ω (fun z : BorderParams n => actualBorderMatrix c z i j) (d,(0,b)) := by
  have h₁ : ContDiff ℝ ω (fun z : BorderParams n => z.2.1) := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ ω (fun z : BorderParams n => z.2.2) := contDiff_snd.comp contDiff_snd
  have hv (k : Fin (n+1)) : ContDiffAt ℝ ω (fun z : BorderParams n => distantV c z.2.1 k) (d,(0,b)) :=
    (contDiffAt_const.sub (h₁.contDiffAt.mul contDiffAt_const)).inv (by simp)
  have htv (k : Fin (n+1)) : ContDiffAt ℝ ω
      (fun z : BorderParams n => z.2.1*distantV c z.2.1 k) (d,(0,b)) := h₁.contDiffAt.mul (hv k)
  have hd (k : Fin (n+1)) : ContDiff ℝ ω (fun z : BorderParams n => Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 z.1 k) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact contDiff_const
    · exact (contDiff_apply ℝ (fun _ => ℝ) l).comp contDiff_fst
  simp only [actualBorderMatrix, Matrix.diagonal_mul, distantBlock]
  cases i with
  | inl k =>
    cases j with
    | inl l =>
      simp only [distantWeights, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply]
      apply (hd k).contDiffAt.mul (contDiffAt_const.sub _)
      by_cases H : k = l
      · subst l
        simp only [Matrix.diagonal_apply_eq]
        exact htv k
      · simp only [Matrix.diagonal_apply_ne _ H]
        exact contDiffAt_const
    | inr l =>
      exact (hd k).contDiffAt.mul (htv k).neg
  | inr k =>
    cases j with
    | inl l => exact h₂.contDiffAt.mul (hv l)
    | inr l =>
      simp only [distantWeights, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, zero_add, Matrix.of_apply]
      exact h₂.contDiffAt.mul (ContDiffAt.sum (fun i _ => hv i))

theorem local_actualBorderEq {n : ℕ} (c : Fin (n+1) → ℝ) (d : Fin n → ℝ) (b : ℝ) :
    ContDiffAt ℝ ω (actualBorderEq c) (d,(0,b)) := by
  apply contDiffAt_pi.mpr
  intro j
  exact local_plusCoefficient (actualBorderMatrix c) _ (local_actualBorderMatrix c d b) (j.val+1)

theorem plusCoefficient_lower_border (A : Matrix ι ι ℝ) (C' : Matrix Unit ι ℝ) (j : ℕ) :
    plusCoefficient (fromBlocks A 0 C' (0 : Matrix Unit Unit ℝ)) j = plusCoefficient A j := by
  unfold plusCoefficient
  have h : 1 + (X : ℝ[X]) • polyLift (fromBlocks A 0 C' (0 : Matrix Unit Unit ℝ)) =
      fromBlocks (1 + (X : ℝ[X]) • polyLift A) 0
        ((X : ℝ[X]) • C'.map C) (1 : Matrix Unit Unit ℝ[X]) := by
    ext i k : 1
    cases i <;> cases k <;> simp [polyLift, Matrix.one_apply]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

theorem actualBorderEq_old {n : ℕ} (c : Fin (n+1) → ℝ) (d : Fin n → ℝ) :
    actualBorderEq c (d,(0,0)) = normalizedOldEq c d := by
  funext j
  unfold actualBorderEq actualBorderMatrix normalizedOldEq
  rw [weighted_border_zero]
  simp only [zero_mul]
  exact plusCoefficient_lower_border _ 0 _

theorem plusCoefficient_zero_of_zero_spectrum (A : Matrix ι ι ℝ)
    (hA : A.charpoly = X ^ Fintype.card ι) {j : ℕ} (hj : j ≠ 0) :
    plusCoefficient A j = 0 := by
  have hneg : (-A).charpoly = X ^ Fintype.card ι := by
    simpa only [neg_one_smul] using zero_charpoly_smul A (-1) hA
  have hv : (-A).charpolyRev = 1 := by
    rw [← Matrix.reverse_charpoly, hneg, ← mul_one ((X : ℝ[X]) ^ Fintype.card ι),
      Polynomial.reverse_X_pow_mul]
    simpa only [map_one] using Polynomial.reverse_C (1 : ℝ)
  unfold plusCoefficient
  have hEq : det (1 + (X : ℝ[X]) • polyLift A) = (-A).charpolyRev := by
    have hh : (-A).map (C : ℝ →+* ℝ[X]) = -(A.map C) := by
      ext i k : 1
      simp [Matrix.map_apply]
    rw [Matrix.charpolyRev, hh, smul_neg, sub_neg_eq_add]
    rfl
  rw [hEq,hv,Polynomial.coeff_one,if_neg hj]

theorem physical_far_implicit_graph {n : ℕ} (c : Fin (n+1) → ℝ) (hc : Function.Injective c) :
    ∃ g : ℝ × ℝ → Fin n → ℝ, g (0,0) = 1 ∧ ContDiffAt ℝ ω g (0,0) ∧
      (∀ᶠ p in 𝓝 (0,0), actualBorderEq c (g p,p) = 0) ∧
      ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)), actualBorderEq c z = 0 ↔ z.1 = g z.2 := by
  have hf : ∀ d, actualBorderEq c (d,(0,0)) = normalizedOldEq c d := actualBorderEq_old c
  have hn (i : Fin (n+1)) : Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (1 : Fin n → ℝ) i = (1 : ℝ) := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have HN : Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (1 : Fin n → ℝ) =
      (1 : Fin (n+1) → ℝ) := funext hn
  have hz : actualBorderEq c (1,(0,0)) = 0 := by
    rw [hf]
    funext j
    simp only [normalizedOldEq, HN, Pi.zero_apply]
    have H : diagonal (1 : Fin (n+1) → ℝ) * ordinaryL c = ordinaryL c := by
      ext i k : 1
      rw [Matrix.diagonal_mul]
      exact one_mul _
    rw [H]
    exact plusCoefficient_zero_of_zero_spectrum _ (ordinaryL_charpoly c hc) (Nat.succ_ne_zero j.val)
  obtain ⟨A, hA⟩ := normalizedOldEq_derivative c hc
  apply regular_zero_graph (actualBorderEq c) 1 (0,0) (local_actualBorderEq c 1 0) hz A
  simpa only [hf] using hA

#print axioms IE28.physical_far_implicit_graph

end
end IE28
