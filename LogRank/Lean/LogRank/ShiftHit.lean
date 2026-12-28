module

public import LogRank.ShiftQuadrature

/-! Hitting every large binary support in a prescribed real subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {U : Angle.Functions Y}

def ind (A : Finset Y) (z : Y) : ℝ := if z ∈ A then 1 else 0

def fluct (A : Finset Y) : Y → ℝ :=
  (Fintype.card Y:ℝ) • ind A - (A.card:ℝ) • (fun _ => (1:ℝ))

theorem ind_count (A : Finset Y) : ∑ z, ind A z = (A.card:ℝ) := by
  simp [ind]

theorem fluct_mem {A : Finset Y} (ha : ind A ∈ U) (h1 : (fun _ => (1:ℝ)) ∈ U) :
    fluct A ∈ zeroSpace U := by
  refine zeroSpace_iff.mpr ⟨U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ h1),?_⟩
  simp only [fluct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,sum_sub_distrib,
    ← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,ind_count,sub_self]

theorem fluct_norm (A : Finset Y) :
    fluct A ⬝ᵥ fluct A =
      (Fintype.card Y:ℝ) * A.card * (Fintype.card Y - (A.card:ℝ)) := by
  have he (z : Y) : ind A z * ind A z = ind A z := by
    by_cases h : z ∈ A <;> simp [ind,h]
  simp only [fluct,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,he,mul_one,one_mul,sum_const,card_univ,nsmul_eq_mul,ind_count]
  ring

/-- Any missed indicator in the given space must have small support.
The estimate counts the complement and permits repeated visits to a point. -/
theorem hit [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i)) (k : ℕ) (U : Angle.Functions Y)
    (h1 : (fun _ => (1:ℝ)) ∈ U) :
    ∃ (L : List I) (y : Y), L.length = k ∧
      ∀ A : Finset Y, ind A ∈ U → (∀ z ∈ grid T L y, z ∉ A) →
        (2^k + finrank ℝ U) * A.card ≤ finrank ℝ U * Fintype.card Y := by
  obtain ⟨L,y,hl,hq⟩ := quadrature ht hb k U
  refine ⟨L,y,hl,?_⟩
  intro A ha he
  by_cases hn : A.card = 0
  · simp [hn]
  have h := hq _ (fluct_mem ha h1) (-(A.card:ℝ))
    (fun z hz => by simp [fluct,ind,he z hz])
  rw [fluct_norm,neg_sq] at h
  have hm : (2^k + (finrank ℝ U:ℝ)) * A.card ≤ (finrank ℝ U:ℝ) * Fintype.card Y := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card Y:ℝ) * A.card)
    linarith only [h]
  exact_mod_cast hm

end LogRank.Translates
