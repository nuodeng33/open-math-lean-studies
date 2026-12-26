import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]

abbrev trRank (S:Set E) := (AlgebraicIndependent.matroid ℚ E).eRk S

theorem adjoin_in_closure {S:Set E} {x:E} (hx:x∈IntermediateField.adjoin ℚ S) :
    x∈(AlgebraicIndependent.matroid ℚ E).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  obtain ⟨a,ha,b,hb,rfl⟩:=IntermediateField.mem_adjoin_iff_div.mp hx
  let A:=Algebra.adjoin ℚ S
  have hA : IsAlgebraic A a := isAlgebraic_algebraMap (A:=E) (⟨a,ha⟩:A)
  have hB : IsAlgebraic A b := isAlgebraic_algebraMap (A:=E) (⟨b,hb⟩:A)
  rw [div_eq_mul_inv]
  exact hA.mul hB.inv

theorem readout_rank {S:Set E} {n:ℕ} {x:Fin n→E} (hx:AlgebraicIndependent ℚ x)
    (hS:∀ j,x j∈IntermediateField.adjoin ℚ S) : (n:ℕ∞)≤trRank S := by
  let M:=AlgebraicIndependent.matroid ℚ E
  have hI:M.Indep (range x):=AlgebraicIndependent.matroid_indep_iff.mpr ((algebraicIndependent_subtype_range hx.injective).mpr hx)
  have hsub:range x⊆M.closure S:=by rintro _ ⟨j,rfl⟩;exact adjoin_in_closure (hS j)
  have H:=M.eRk_mono hsub
  rw [M.eRk_closure_eq,hI.eRk_eq_encard,hx.injective.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at H
  exact H

theorem rank_range_le {n:ℕ} (x:Fin n→E) : trRank (range x)≤n := by
  refine ((AlgebraicIndependent.matroid ℚ E).eRk_le_encard _).trans ?_
  rw [←image_univ]
  exact (encard_image_le x univ).trans (by simp [encard_univ,ENat.card_eq_coe_fintype_card])

theorem rank_range_dep {n:ℕ} (x:Fin n→E) (h:¬AlgebraicIndependent ℚ x) : trRank (range x)<n := by
  classical
  let M:=AlgebraicIndependent.matroid ℚ E
  by_cases hi:Function.Injective x
  · have hd : ¬M.Indep (range x) := by
      change ¬(AlgebraicIndependent.matroid ℚ E).Indep (range x)
      intro H
      have H' : AlgebraicIndependent ℚ (Subtype.val : range x→E) := AlgebraicIndependent.matroid_indep_iff.mp H
      exact h ((algebraicIndependent_subtype_range hi).mp H')
    have H:=M.eRk_lt_encard_of_dep_of_finite (finite_range x)
      ((M.not_indep_iff (by simp [M])).1 hd)
    rw [hi.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at H
    exact H
  · have hcard:(Finset.univ.image x).card<n := by
      have hn:(Finset.univ.image x).card≠(Finset.univ:Finset (Fin n)).card := by
        intro H
        exact hi (by simpa using (Finset.card_image_iff).1 H)
      have H:=lt_of_le_of_ne (Finset.card_image_le (s:=Finset.univ) (f:=x)) hn
      simpa using H
    refine lt_of_le_of_lt (M.eRk_le_encard _) ?_
    have hset : range x = ((Finset.univ.image x : Finset E):Set E) := by simp
    rw [hset,Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hcard

/-- Affine elimination over an arbitrary intermediate field. -/
theorem affine_mem (K:IntermediateField ℚ E) {a b x:E} (ha:a∈K) (hb:b∈K) (ha0:a≠0)
    (H:a*x+b=0) : x∈K := by
  have hx:x= -b/a := by apply (eq_div_iff ha0).2;linear_combination H
  rw [hx]
  exact K.div_mem (K.neg_mem hb) ha

/-- Cramer's rule with no change in the coefficient field. -/
theorem matrix_solve_mem {n:ℕ} (K:IntermediateField ℚ E)
    (A:Matrix (Fin n) (Fin n) E) (x y:Fin n→E) (ha:∀ i j,A i j∈K) (hy:∀ i,y i∈K)
    (hd:A.det≠0) (h:A*ᵥx=y) : ∀ i,x i∈K := by
  classical
  have hdK : A.det∈K := by
    rw [Matrix.det_apply']
    exact K.sum_mem fun s _=>K.mul_mem (by simp) (K.prod_mem fun i _=>ha _ _)
  have H:=Matrix.mulVec_cramer A y
  have hx:A.cramer y=A.det • x := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hd))) (by rw [H,Matrix.mulVec_smul,h])
  intro j
  have Hc:A.cramer y j∈K := by
    rw [Matrix.cramer_apply,Matrix.det_apply']
    apply K.sum_mem
    intro s hs
    apply K.mul_mem (by simp)
    apply K.prod_mem
    intro i hi
    change Function.update (A (s i)) j (y (s i)) i ∈ K
    by_cases hj:i=j
    · subst i; rw [Function.update_self];exact hy _
    · rw [Function.update_of_ne hj];exact ha _ _
  have hxj:x j=A.cramer y j/A.det := by
    apply (eq_div_iff hd).2
    rw [hx,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hxj]
  exact K.div_mem Hc hdK

#print axioms readout_rank
#print axioms rank_range_dep
#print axioms matrix_solve_mem
end
end MultiplicationBudget.BReflection.QuarterRank
