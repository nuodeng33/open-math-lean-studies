module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic

@[expose] public section

/-! Ordered singular values of a real symmetric matrix. A square is
certified via the Gram characteristic polynomial, including multiplicity. -/
namespace MAIS.O6
open Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

def eigOrder (h : A.IsHermitian) : Fin (Fintype.card I) ≃ I :=
  (Tuple.sort (fun i => -|h.eigenvalues ((Fintype.equivFin I).symm i)|)).trans
    (Fintype.equivFin I).symm

def σ (h : A.IsHermitian) (i : Fin (Fintype.card I)) := |h.eigenvalues (eigOrder h i)|

theorem σ_nonneg (h : A.IsHermitian) (i) : 0 ≤ σ h i := abs_nonneg _

theorem σ_antitone (h : A.IsHermitian) : Antitone (σ h) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort
    (fun t => -|h.eigenvalues ((Fintype.equivFin I).symm t)|) hij)

open Polynomial in
theorem gram_poly (h : A.IsHermitian) :
    (Aᵀ * A).charpoly = ∏ i, (X - C ((σ h i)^2)) := by
  let U := h.eigenvectorUnitary
  let D := diagonal h.eigenvalues
  have ht : Aᵀ = A := by simpa using h.eq
  have hd : A = (U : Matrix I I ℝ) * D * star (U : Matrix I I ℝ) := by
    simpa [U,D,Function.comp_def] using h.spectral_theorem
  have he : Aᵀ * A = (U : Matrix I I ℝ) * (D * D) * star (U : Matrix I I ℝ) := by
    rw [ht]
    conv_lhs => rw [hd]
    simp only [mul_assoc]
    rw [← mul_assoc (star (U : Matrix I I ℝ)),Unitary.coe_star_mul_self,one_mul]
  rw [he,charpoly_mul_comm,← mul_assoc,Unitary.coe_star_mul_self,one_mul]
  unfold D
  rw [diagonal_mul_diagonal,charpoly_diagonal]
  symm
  apply Fintype.prod_equiv (eigOrder h)
  intro i
  simp [σ,sq]

def column (h : A.IsHermitian) (k i : I) := (h.eigenvectorUnitary : Matrix I I ℝ) i k

theorem row_unit (h : A.IsHermitian) (i : I) :
    ∑ k, column h k i ^ 2 = 1 := by
  have hr := congrArg (fun M : Matrix I I ℝ => M i i)
    (Unitary.coe_mul_star_self h.eigenvectorUnitary)
  simpa [column,Matrix.mul_apply,Matrix.star_eq_conjTranspose,sq] using hr

theorem entry_expansion (h : A.IsHermitian) (i j : I) :
    A i j = ∑ k, h.eigenvalues k * (column h k i * column h k j) := by
  have he := congrArg (fun M : Matrix I I ℝ => M i j) h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at he
  simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,star_trivial,Function.comp_apply] at he
  exact he.trans (Finset.sum_congr rfl fun k _ => by simp [column]; ring)

private theorem weighted (h : A.IsHermitian) (S : Finset I)
    (L : ℝ) (hl : 0 ≤ L) (hs : ∀ k ∈ S, |h.eigenvalues k| ≤ L) (i j : I) :
    |∑ k ∈ S, h.eigenvalues k * (column h k i * column h k j)| ≤ L := by
  calc
    _ ≤ ∑ k ∈ S, |h.eigenvalues k * (column h k i * column h k j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, L/2 * (column h k i ^ 2 + column h k j ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hs k hk) (abs_nonneg _)).trans
      rw [abs_mul,show L / 2 * (column h k i ^ 2 + column h k j ^ 2) =
          L * ((column h k i ^ 2 + column h k j ^ 2)/2) by ring]
      apply mul_le_mul_of_nonneg_left _ hl
      nlinarith [sq_nonneg (|column h k i| - |column h k j|),sq_abs (column h k i),sq_abs (column h k j)]
    _ ≤ ∑ k, L/2 * (column h k i ^ 2 + column h k j ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity
    _ = L := by rw [← Finset.mul_sum,Finset.sum_add_distrib,row_unit,row_unit]; ring

/-- Isolate the first rank-one term with entrywise error at most the
second singular value, counting multiplicities even for ties. -/
theorem rank_one_tail (h : A.IsHermitian) (hn : 2 ≤ Fintype.card I) :
    (∀ i j, |A i j| ≤ σ h ⟨0,by omega⟩) ∧
    ∃ B : Matrix I I ℝ,
      (∀ i j k l, B i j * B k l = B i l * B k j) ∧
      ∀ i j, |A i j - B i j| ≤ σ h ⟨1,by omega⟩ := by
  let t := eigOrder h ⟨0,by omega⟩
  constructor
  · intro i j
    rw [entry_expansion h]
    apply weighted h _ _ (σ_nonneg _ _)
    intro k _
    obtain ⟨a,rfl⟩ := (eigOrder h).surjective k
    exact σ_antitone h (show (⟨0,by omega⟩ : Fin (Fintype.card I)) ≤ a from Nat.zero_le a.val)
  · refine ⟨Matrix.of (fun i j => h.eigenvalues t * (column h t i * column h t j)),?_,?_⟩
    · intro i j k l
      simp only [Matrix.of_apply]; ring
    · intro i j
      rw [entry_expansion h,← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        Matrix.of_apply,add_sub_cancel_left]
      apply weighted h _ _ (σ_nonneg _ _)
      intro k hk
      obtain ⟨a,rfl⟩ := (eigOrder h).surjective k
      have ha : a ≠ (⟨0,by omega⟩ : Fin (Fintype.card I)) := fun he => (Finset.mem_erase.mp hk).1 (congrArg (eigOrder h) he)
      exact σ_antitone h (show (⟨1,by omega⟩ : Fin (Fintype.card I)) ≤ a from
        Nat.pos_of_ne_zero (fun e => ha (Fin.ext e)))

omit [DecidableEq I] in
theorem hermitian_gram (A : Matrix I I ℝ) : (Aᵀ * A).IsHermitian := by
  unfold Matrix.IsHermitian
  simp

/-- Descending eigenvalues of the real Gram matrix, with multiplicity. -/
def singular (A : Matrix I I ℝ) (i : Fin (Fintype.card I)) :=
  Real.sqrt ((hermitian_gram A).eigenvalues₀ i)

open Polynomial in
theorem singular_eq (h : A.IsHermitian) (i : Fin (Fintype.card I)) : singular A i = σ h i := by
  have hroots : (Aᵀ*A).charpoly.roots =
      Multiset.map (fun j => σ h j ^ 2) Finset.univ.val := by
    rw [gram_poly h]
    suffices ∀ f : Fin (Fintype.card I) → ℝ, (∏ j, (X - C (f j))).roots =
        Multiset.map f Finset.univ.val from this _
    intro f
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone (fun j => σ h j ^ 2) :=
    fun a b hab => pow_le_pow_left₀ (σ_nonneg _ b) (σ_antitone h hab) 2
  have hspec : (hermitian_gram A).eigenvalues₀ = fun j => σ h j ^ 2 := by
    rw [← List.ofFn_inj,← (hermitian_gram A).sort_roots_charpoly_eq_eigenvalues₀,hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real,Multiset.coe_sort]
    rw [List.mergeSort_of_pairwise]
    exact List.pairwise_ofFn.mpr (fun i j hij => decide_eq_true (hanti hij.le))
  rw [singular,hspec,Real.sqrt_sq (σ_nonneg h i)]

#print axioms singular_eq
#print axioms rank_one_tail
#print axioms gram_poly
#print axioms entry_expansion
end
end MAIS.O6
