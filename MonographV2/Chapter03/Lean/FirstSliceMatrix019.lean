import FirstSliceBezout019
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A fixed-size coefficient matrix over K for the last univariate
step. Its entries are coefficients of the 15 tested polynomials and
their shifts. One additional column is the target D^59. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000
variable {K : Type} [Field K]

abbrev Row := Fin 118
abbrev Col := ReducedIndex × Fin 60

theorem column_count : Fintype.card Col=900 := by
  rw [Fintype.card_prod,count_indices,Fintype.card_fin]

def encode (v : Col → K) (i : ReducedIndex) :=
  ∑ j : Fin 60, Polynomial.C (v (i,j))*Polynomial.X^j.val

def coeffs (u : ReducedIndex → K[X]) (j : Col) : K := (u j.1).coeff j.2.val

theorem reconstruct {u : ReducedIndex → K[X]} (h : ∀ i, Cap (u i) 59) :
    encode (coeffs u)=u := by
  funext i
  have hi : (u i).natDegree < 60 := Nat.lt_succ_of_le (h i)
  unfold encode coeffs
  rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C ((u i).coeff j)*Polynomial.X^j)]
  exact ((u i).as_sum_range_C_mul_X_pow' hi).symm

theorem encode_cap (x : Col → K) (i : ReducedIndex) : Cap (encode x i) 59 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  have hx := (Cap.const (x (i,j))).mul ((Cap.var K).pow j.val)
  exact hx.widen (by omega)

variable (a : Slice K)

def matrix : Matrix Row Col K := Matrix.of fun i j =>
  (Polynomial.X^j.2.val*a.selected j.1).coeff i.val

def target (i : Row) := (a.den^59).coeff i.val

def augment : Matrix Row (Option Col) K := Matrix.of fun i j =>
  match j with
  | none => a.target i
  | some k => a.matrix i k

theorem apply_entry (x : Col → K) (i : Row) :
    a.matrix.mulVec x i = (∑ j, encode x j*a.selected j).coeff i.val := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [encode,Finset.sum_mul,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  change (Polynomial.X^k.val*a.selected j).coeff i.val*x (j,k) =
    (Polynomial.C (x (j,k))*Polynomial.X^k.val*a.selected j).coeff i.val
  rw [mul_assoc,Polynomial.coeff_C_mul,mul_comm]

theorem linear_system [IsAlgClosed K] (ha : a.linear) :
    a.excluded ↔ ∃ x : Col → K, a.matrix.mulVec x=a.target := by
  rw [a.bounded_bezout ha]
  constructor
  · rintro ⟨u,hu,hs⟩
    refine ⟨coeffs u,?_⟩
    funext i
    rw [a.apply_entry,reconstruct hu,hs]
    rfl
  · rintro ⟨x,hx⟩
    have hl : (∑ j, encode x j*a.selected j).natDegree ≤ 117 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact (encode_cap x j).mul (test_cap ha (testIdx j))
    have hr : (a.den^59).natDegree ≤ 117 :=
      ((den_cap ha).pow 59).widen (by decide)
    refine ⟨encode x,encode_cap x,(Polynomial.ext_iff_natDegree_le hl hr).mpr ?_⟩
    intro i hi
    have hz := congrFun hx (⟨i,Nat.lt_succ_of_le hi⟩ : Row)
    rw [a.apply_entry] at hz
    exact hz

theorem rank_drop_iff :
    a.augment.rank = a.matrix.rank ↔ ∃ x : Col → K, a.matrix.mulVec x=a.target := by
  let U := Submodule.span K (Set.range a.matrix.col)
  let V := Submodule.span K (Set.range a.augment.col)
  have incl : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨some j,rfl⟩
  have ht : a.target ∈ V := Submodule.subset_span ⟨none,rfl⟩
  have hu : a.target ∈ U ↔ ∃ x : Col → K, a.matrix.mulVec x=a.target := by
    unfold U
    rw [←Matrix.range_mulVecLin]
    exact LinearMap.mem_range
  rw [←hu]
  change Module.finrank K V = Module.finrank K U ↔ _
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq incl h.symm]
    exact ht
  · intro h
    have sub : V≤U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_|j,rfl⟩
      · exact h
      · exact Submodule.subset_span ⟨j,rfl⟩
    rw [le_antisymm sub incl]

theorem rank_test [IsAlgClosed K] (ha : a.linear) :
    a.passes ↔ a.x≠0 ∧ a.augment.rank ≠ a.matrix.rank := by
  rw [passes,a.linear_system ha,←a.rank_drop_iff]

theorem rank_three [CharP K 31] [IsAlgClosed K] :
    (∃ z : ℕ → K, equations z ∧ z 1≠0 ∧ D z≠0) ↔
      (∃ d x f : K, f≠0 ∧ x≠0 ∧ (primary d x f).augment.rank ≠ (primary d x f).matrix.rank) ∨
      (∃ d x : K, coeffH d x≠0 ∧ x≠0 ∧
        (secondary d x).augment.rank ≠ (secondary d x).matrix.rank) ∨
      (∃ x h : K, x^2=3 ∧ x≠0 ∧
        (exceptional x h).augment.rank ≠ (exceptional x h).matrix.rank) := by
  rw [open_three_criterion,ThreeOrFewer]
  simp only [rank_test _ (primary_linear _ _ _),rank_test _ (secondary_linear _ _),
    rank_test _ (exceptional_linear _ _)]
  rfl

#print axioms column_count
#print axioms apply_entry
#print axioms linear_system
#print axioms rank_drop_iff
#print axioms rank_test
#print axioms rank_three
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
