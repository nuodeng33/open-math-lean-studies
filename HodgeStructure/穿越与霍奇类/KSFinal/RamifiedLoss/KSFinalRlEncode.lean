import KSFinalRpUniversal
import Mathlib.Order.Interval.Finset.Fin

namespace KSFinal
noncomputable section
namespace RamifiedLoss
open RamifiedJet RamifiedPattern SpectralMenu StructureCompetition SupportChoice
open scoped Classical

variable {K : Type} [Field K] {q n e i m N H W B r k : ℕ}

abbrev Costs (n m W : ℕ) := Fin n → Fin m → Fin (W+1)

abbrev Bits (n m W : ℕ) := Table m (n*(W+1))

def miss (M : Costs n m W) (i : Fin n) (j : Fin m) : Finset (Fin (W+1)) :=
  Finset.Ioc 0 (M i j)

def slot (i : Fin n) (b : Fin (W+1)) := finProdFinEquiv (i,b)

def encode (M : Costs n m W) : Bits n m W := fun j =>
  Finset.univ.filter fun x =>
    (finProdFinEquiv.symm x).2 ∉ miss M (finProdFinEquiv.symm x).1 j

theorem encoded (M : Costs n m W) (i : Fin n) (j : Fin m) (b : Fin (W+1)) :
    slot i b ∈ encode M j ↔ b ∉ miss M i j := by
  simp only [slot,encode,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]

theorem count (M : Costs n m W) (i : Fin n) (j : Fin m) :
    (miss M i j).card = (M i j).val := by
  simp [miss, Fin.card_Ioc]

theorem free (M : Costs n m W) (i : Fin n) (j : Fin m) :
    (0 : Fin (W+1)) ∉ miss M i j := by
  simp [miss]

theorem encode_injective (n m W : ℕ) : Function.Injective (@encode n m W) := by
  intro M M' h
  funext i j
  have he : miss M i j = miss M' i j := by
    ext b
    have hz := encoded M i j b
    rw [h,encoded] at hz
    exact (not_iff_not.mp hz).symm
  apply Fin.ext
  rw [← count,← count,he]

end RamifiedLoss
end
end KSFinal
