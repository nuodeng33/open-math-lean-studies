module

public import CompressionSpectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! Local compressed spectral graph with the actual positive determinant
scale built in. At δ=0 its first-coordinate Jacobian is the already proved
ordinary nilpotent Jacobian, rather than a new numerical claim. -/
open Filter Topology Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

abbrev CompressionParam (n : ℕ) := (Fin n → ℝ) × ℝ

def compressionScale {n : ℕ} (x : Fin (n+1) → ℝ) (z : CompressionParam n) : ℝ :=
  (((∏ i, compressedNodes x z.2 i) / ((Nat.factorial (n+1) : ℝ) * ∏ i, z.1 i)) : ℝ) ^
    ((((n+1 : ℕ) : ℝ))⁻¹)

def compressionSystem {n : ℕ} (x : Fin (n+1) → ℝ) (z : CompressionParam n) (j : Fin n) : ℝ :=
  plusCoefficient (diagonal (Fin.cons 1 z.1) * compressedK x z.2) (j.val+1) -
    ((n+1).choose (j.val+1) : ℝ) * (z.2/compressionScale x z)^(j.val+1)

private theorem analytic_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (S : Finset ι) (f : ι → E → ℝ)
    (h : ∀ i ∈ S, ContDiffAt ℝ ω (f i) a) : ContDiffAt ℝ ω (fun z => ∏ i ∈ S, f i z) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ω (fun _ : E => (1 : ℝ)) a)
  | insert i s hi ih =>
    exact (by simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

theorem compressionScale_at_zero {n : ℕ} (x : Fin (n+1) → ℝ) :
    compressionScale x (1,0) = (1/(Nat.factorial (n+1) : ℝ)) ^ ((((n+1 : ℕ) : ℝ))⁻¹) := by
  simp [compressionScale,compressedNodes]

theorem compressionScale_smooth {n : ℕ} (x : Fin (n+1) → ℝ) :
    ContDiffAt ℝ ω (compressionScale x) (1,0) := by
  have h₁ : ContDiffAt ℝ ω (fun z : CompressionParam n => ∏ i, compressedNodes x z.2 i) (1,0) := by
    apply analytic_finset_prod
    intro i _
    have H : ContDiffAt ℝ ω (fun z : CompressionParam n => z.2) (1,0) := contDiff_snd.contDiffAt
    exact contDiffAt_const.add (H.mul contDiffAt_const)
  have h₂ : ContDiffAt ℝ ω (fun z : CompressionParam n => ∏ i, z.1 i) (1,0) := by
    apply analytic_finset_prod
    intro i _
    exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).contDiffAt
  have hn : (Nat.factorial (n+1) : ℝ) ≠ 0 := by positivity
  have h₃ := h₁.div ((contDiffAt_const : ContDiffAt ℝ ω
    (fun _ : CompressionParam n => (Nat.factorial (n+1) : ℝ)) (1,0)).mul h₂) (by simpa using hn)
  apply h₃.rpow_const_of_ne
  simpa [compressedNodes] using hn

theorem compressionSystem_zero_slice {n : ℕ} (x : Fin (n+1) → ℝ) (u : Fin n → ℝ) :
    compressionSystem x (u,0) = normalizedOldEq x u := by
  funext j
  simp [compressionSystem,compressedK,normalizedOldEq]

theorem compressionSystem_smooth {n : ℕ} (x : Fin (n+1) → ℝ) :
    ContDiffAt ℝ ω (compressionSystem x) (1,0) := by
  apply contDiffAt_pi.mpr
  intro j
  have H : ContDiffAt ℝ ω (fun z : CompressionParam n => z.2) (1,0) := contDiff_snd.contDiffAt
  have hN : ContDiffAt ℝ ω (fun z : CompressionParam n => z.2/compressionScale x z) (1,0) := by
    apply H.div (compressionScale_smooth x)
    rw [compressionScale_at_zero]
    positivity
  have hK (i) : ContDiffAt ℝ ω
      (fun z : CompressionParam n => z.2/compressedNodes x z.2 i) (1,0) :=
    H.div (contDiffAt_const.add (H.mul contDiffAt_const)) (by simp [compressedNodes])
  unfold compressionSystem
  apply ContDiffAt.sub _ (contDiffAt_const.mul (hN.pow _))
  apply local_plusCoefficient
  intro i k
  simp only [Matrix.diagonal_mul,compressedK,Matrix.add_apply]
  have hU : ContDiffAt ℝ ω (fun z : CompressionParam n => (Fin.cons (1 : ℝ) z.1 : Fin (n+1) → ℝ) i) (1,0) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiffAt_const
    · change ContDiffAt ℝ ω (fun z : CompressionParam n => z.1 i) (1,0)
      exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).contDiffAt
  apply hU.mul
  apply contDiffAt_const.add
  by_cases h : i = k
  · subst k
    simpa only [Matrix.diagonal_apply_eq] using hK i
  · simpa only [Matrix.diagonal_apply_ne _ h] using (contDiffAt_const : ContDiffAt ℝ ω
      (fun _ : CompressionParam n => (0 : ℝ)) (1,0))

theorem actual_compression_graph {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Function.Injective x) :
    ∃ g : ℝ → Fin n → ℝ, g 0 = 1 ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ δ in 𝓝 0, compressionSystem x (g δ,δ) = 0) ∧
      ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0 : ℝ)),
        compressionSystem x z = 0 ↔ z.1 = g z.2 := by
  have hZ : compressionSystem x (1,0) = 0 := by
    rw [compressionSystem_zero_slice]
    funext j
    have h1 : (Fin.cons 1 (1 : Fin n → ℝ) : Fin (n+1) → ℝ) = 1 := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i <;> rfl
    simp only [normalizedOldEq,h1,Pi.zero_apply]
    have hDiag : diagonal (1 : Fin (n+1) → ℝ) = 1 := by
      change diagonal (fun _ : Fin (n+1) => (1 : ℝ)) = 1
      exact Matrix.diagonal_one
    rw [hDiag, Matrix.one_mul]
    exact plusCoefficient_zero_of_zero_spectrum _ (ordinaryL_charpoly x hx) (Nat.succ_ne_zero _)
  obtain ⟨E,hE⟩ := normalizedOldEq_derivative x hx
  exact regular_zero_graph (compressionSystem x) 1 0 (compressionSystem_smooth x) hZ E
    (by simpa only [compressionSystem_zero_slice] using hE)

#print axioms IE28.actual_compression_graph

end
end IE28
