module

public import StructureCompetition.IsolatedGaps.TestRows

/-! A rank test in the actual real coefficient space before reducing modulo the new twelve. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev Twelve := Fin 12 → ℝ

def certifiedColumn (l : Level) (σ : Side) (i : Fin 12) :=
  realizeTerms (listColumn l σ i)

variable {l : Level} {σ : Side} {q : ℝ[X]} {j : Fin 12} {x : Twelve}

theorem RowProof.detect (h : RowProof l σ j) (hd : q.natDegree ≤ l.degree)
    (he : (∑ i : Fin 12, x i • certifiedColumn l σ i) + q*realizeTerms (listD l σ) = 0) :
    x j = 0 := by
  obtain ⟨w,m,hm,hc,hu⟩ := h
  have ht (i : Fin 12) :
      lookup w (certifiedColumn l σ i) = if i=j then (m:ℝ) else 0 := by
    rw [certifiedColumn,lookup_real,hc]
    split <;> simp
  have hr := congrArg (lookup w) he
  rw [map_add,lookup_multiple hu hd,add_zero,map_zero,map_sum,Finset.sum_eq_single j] at hr
  · rw [map_smul,smul_eq_mul,ht,ite_eq_left rfl] at hr
    exact (mul_eq_zero.mp hr).resolve_right (by exact_mod_cast hm)
  · intro i _ hi
    rw [map_smul,ht,ite_eq_right hi,smul_zero]
  simp

theorem Certified.independent (h : Certified l σ) (hd : q.natDegree ≤ l.degree)
    (he : (∑ i : Fin 12, x i • certifiedColumn l σ i) + q*realizeTerms (listD l σ) = 0) :
    x = 0 := funext fun j => (h j).detect hd he

def witnessPrefix (l : Level) (σ : Side) := normal l 1 (parG l σ) σ.code

lemma cast_a (σ : Side) : (paramA σ:ℝ) = σ.code := by cases σ <;> norm_num [paramA,Side.code]

lemma witness_u (l : Level) (σ : Side) :
    (witnessPrefix l σ).h6 = (parU l σ:ℝ) := by
  simp only [witnessPrefix,normal,slopeU,parU,Int.cast_add,Int.cast_natCast,Int.cast_sub,
    Int.cast_mul,Int.cast_one,cast_a,one_pow,mul_one]

lemma witness_d (l : Level) (σ : Side) :
    (witnessPrefix l σ).d = (parD l σ:ℝ) := by
  simp only [witnessPrefix,normal,slopeD,parD,Int.cast_add,Int.cast_natCast,Int.cast_sub,
    Int.cast_mul,Int.cast_neg,Int.cast_one,cast_a,one_pow,mul_one]

lemma witness_w (l : Level) (σ : Side) :
    (witnessPrefix l σ).h3 = (parU l σ:ℝ)+1 := by
  change (witnessPrefix l σ).h6 + ((parG l σ:ℝ)-1-(l.k-1:ℝ)*(witnessPrefix l σ).d)/l.k = _
  rw [witness_u,witness_d]
  have hk := k_nonzero l
  simp only [parG,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_sub]
  field_simp
  ring

end

end StructureCompetition.IsolatedGaps
