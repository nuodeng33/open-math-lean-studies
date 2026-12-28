module

public import ReverseBounds.Apply
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {S T : IntermediateField ℚ K}
  {p q : K[X]} {V : Space K} {n : ℕ}

def Over (S : IntermediateField ℚ K) (p : K[X]) : Prop := ∀ n, p.coeff n ∈ S

theorem Over.mono (h : Over S p) (ht : S ≤ T) : Over T p :=
  fun n => ht (h n)

theorem Over.mul (h : Over S p) (g : Over S q) : Over S (p*q) := by
  intro j
  rw [coeff_mul]
  exact S.sum_mem fun i _ => S.mul_mem (h _) (g _)

def act (f : Module.Dual S K) (p : K[X]) :=
  ∑ j ∈ p.support, C (f (p.coeff j) : K) * X^j

lemma coeff_act (f : Module.Dual S K) (p : K[X]) (j : ℕ) :
    (act f p).coeff j = (f (p.coeff j) : K) := by
  rw [act,finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm h)]
  intro h
  rw [notMem_support_iff.mp h,map_zero]
  simp

lemma degree_act (f : Module.Dual S K) (hp : p.natDegree ≤ n) :
    (act f p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_act,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj),map_zero]
  rfl

lemma act_add (f : Module.Dual S K) (p q : K[X]) :
    act f (p+q) = act f p + act f q := by
  ext n
  simp only [coeff_add,coeff_act,map_add,IntermediateField.coe_add]

lemma scale_scalar (f : Module.Dual S K) {a : K} (ha : a ∈ S) (b : K) :
    (f (a*b) : K) = a * (f b : K) := by
  let x : S := ⟨a,ha⟩
  change (f (x • b) : K) = _
  rw [map_smul,smul_eq_mul,IntermediateField.coe_mul]

lemma scalar_zero (f : Module.Dual S K) (h : f 1 = 0) {a : K} (ha : a ∈ S) :
    (f a : K) = 0 := by
  simpa [h] using scale_scalar f ha 1

lemma act_scaled (f : Module.Dual S K) (hp : Over S p) (a : K) :
    act f (a • p) = (f a : K) • p := by
  ext j
  simp only [coeff_act,smul_eq_C_mul,coeff_C_mul]
  rw [mul_comm a,scale_scalar f (hp j),mul_comm]

lemma act_mul (f : Module.Dual S K) (h : Over S p) (q : K[X]) :
    act f (p*q) = p * act f q := by
  ext n
  rw [coeff_act,coeff_mul,coeff_mul,map_sum]
  change S.val _ = _
  rw [map_sum S.val]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_act]; exact scale_scalar f (h _) _

lemma over_of_killed (h : ∀ f : Module.Dual S K, f 1 = 0 → act f p = 0) : Over S p := by
  intro j
  by_contra outside
  have hx : p.coeff j ∉ Submodule.span S ({1} : Set K) := by
    intro hx
    obtain ⟨x,he⟩ := Submodule.mem_span_singleton.mp hx
    change (x:K) * 1 = _ at he
    rw [mul_one] at he
    exact outside (he ▸ x.property)
  obtain ⟨f,nz,bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hf : f 1 = 0 := by
    rw [← Submodule.mem_bot (R := S),← bot]
    exact Submodule.mem_map.mpr ⟨1,Submodule.subset_span (Set.mem_singleton _),rfl⟩
  apply nz
  apply Subtype.ext
  change (f (p.coeff j) : K) = 0
  rw [← coeff_act,h f hf,coeff_zero]

end
end MultiplicationBudget.ReverseBounds
