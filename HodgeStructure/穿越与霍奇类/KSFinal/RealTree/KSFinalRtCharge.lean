import KSFinalRtThird

namespace KSFinal
namespace RealTree

open RealPairs

def flipSign (b : Bool) (x : ℤ) := if b then -x else x
def align (x : ℤ) := decide (x < 0)

theorem signed_bound (b : Bool) (x : ℤ) : flipSign b x ≤ (x.natAbs : ℤ) := by
  unfold flipSign; split <;> omega

theorem signed_best (x : ℤ) : flipSign (align x) x = (x.natAbs : ℤ) := by
  simp only [flipSign,align,decide_eq_true_eq]
  split <;> omega

theorem signed_packet (x : ℤ) (n : ℕ) (h : x.natAbs ≤ n)
    (e : x.natAbs % 2 = n % 2) :
    ∃ p q : ℕ, p+q = n ∧ (p:ℤ) - q = x := by
  by_cases hx : 0 ≤ x
  · exact ⟨x.natAbs + (n-x.natAbs)/2, (n-x.natAbs)/2, by omega, by omega⟩
  · exact ⟨(n-x.natAbs)/2, x.natAbs + (n-x.natAbs)/2, by omega, by omega⟩

variable {ι : Type*} [Fintype ι]

def charges (x : ι → ℤ) : Counts ι := fun i => (x i).natAbs

theorem best_shift (x : ι → ℤ) :
    (∀ s : ι → Bool, (∑ i, flipSign (s i) (x i)) ≤ (total (charges x) : ℤ)) ∧
      ∃ s : ι → Bool, (∑ i, flipSign (s i) (x i)) = (total (charges x) : ℤ) := by
  unfold total charges
  simp only [Nat.cast_sum]
  exact ⟨fun s => Finset.sum_le_sum fun _ _ => signed_bound _ _,
    fun i => align (x i), Finset.sum_congr rfl fun _ _ => signed_best _⟩

theorem signed_grid (o : ι) (x y : ι → ℤ)
    (e : total (charges x) % 2 = total (charges y) % 2) :
    ∃ a b : Counts ι, Nonempty (Tokens a ≃ Tokens b) ∧
      Fintype.card (Tokens a) = level (charges x) (charges y) ∧
      (∀ i, ∃ p q : ℕ, p+q = a i ∧ (p:ℤ) - q = x i) ∧
      (∀ i, ∃ p q : ℕ, p+q = b i ∧ (p:ℤ) - q = y i) := by
  obtain ⟨a,b,ha,hb,m,h⟩ := (complete_grid o _ _ e).1
  exact ⟨a,b,h,m,fun i => signed_packet _ _ (ha i).1 (ha i).2,
    fun i => signed_packet _ _ (hb i).1 (hb i).2⟩

end RealTree
end KSFinal
