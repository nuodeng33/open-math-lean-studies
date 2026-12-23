module

public import FourierSharing.Pointwise

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}

def value (S : Finset ℕ) (i : S) : ℤ := i.val

def uniform (S : Finset ℕ) : ℝ → ℂ := fourier (value S)

lemma distribution (ne : S.Nonempty) : Spectral (uniform S) := by
  have := ne.to_subtype
  exact ⟨S,inferInstance,inferInstance,value S,rfl⟩

lemma uniform_sum (S : Finset ℕ) (t : ℝ) :
    uniform S t = (∑ z ∈ S, tone (z:ℕ) t) / (S.card:ℂ) := by
  rw [uniform,fourier,Fintype.expect_eq_sum_div_card,Fintype.card_coe]
  congr 1
  exact S.sum_attach (fun z => tone z t)

lemma uniform_square (ne : S.Nonempty) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖uniform S t‖^2) = 1/(S.card:ℝ) := by
  have := ne.to_subtype
  have inj : Function.Injective (value S) :=
    fun _ _ eq => Subtype.ext (Int.ofNat_inj.mp eq)
  rw [uniform,parseval inj,Fintype.card_coe]

def allP (U : Finset ι) (P : ι → Finset ℕ) := U.biUnion P

def portions (U : Finset ι) (P : ι → Finset ℕ) (i : ι) :=
  ((P i).card:ℝ)/(allP U P).card

structure Groups (U : Finset ι) (P : ι → Finset ℕ) (j : ι) : Prop where
  first : j ∈ U
  live : ∀ i ∈ U, (P i).Nonempty
  apart : (U : Set ι).PairwiseDisjoint P

theorem Groups.nonempty (h : Groups U P j) : (allP U P).Nonempty := by
  obtain ⟨z,mem⟩ := h.live _ h.first
  exact ⟨z,mem_biUnion.mpr ⟨j,h.first,mem⟩⟩

theorem Groups.normal (h : Groups U P j) : (∑ i ∈ U, portions U P i) = 1 := by
  have live := card_pos.mpr h.nonempty
  simp only [portions,←Finset.sum_div,←Nat.cast_sum]
  rw [←card_biUnion h.apart,show U.biUnion P = allP U P from rfl]
  exact div_self (by positivity)

theorem Groups.pool (h : Groups U P j) (t : ℝ) :
    weighted U (portions U P) (fun i => uniform (P i) t) = uniform (allP U P) t := by
  rw [weighted,uniform_sum,allP,sum_biUnion h.apart,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have ne : ((P i).card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr (h.live i hi)).ne'
  have big : ((allP U P).card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr h.nonempty).ne'
  rw [uniform_sum,portions,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    show U.biUnion P = allP U P from rfl]
  field_simp

end
end MultiplicationBudget.FourierSharing
