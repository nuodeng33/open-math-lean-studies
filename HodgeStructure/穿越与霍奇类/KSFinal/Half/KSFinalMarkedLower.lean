import KSFinalStableWords

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def five : Finset Axis := {2,3,4,5,6}
def four : Finset Axis := {2,3,4,5}
def trial : QMat := ((system one_ne_zero).word five).val
def factor : QMat := ((system one_ne_zero).word four).val

theorem steady {d : ℚ} (hd : d ≠ 0) (s : Finset Axis) (hs : s ⊆ five) :
    ((system hd).word s).val = ((system one_ne_zero).word s).val := by
  apply Family.letters_equal
  intro i hi
  have h := hs (Finset.mem_toList.mp hi)
  simp only [five,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem trial_ne : trial ≠ 0 := ((system one_ne_zero).word five).isUnit.ne_zero

theorem factor_similarity : ∃ c : ℚ, 0 < c ∧
    (Energy.frobenius ℚ KSFull.C).similar (LinearMap.mulLeft ℚ factor) c :=
  actual_adapted.word_similar four.toList

variable (L : Type*) [Field L] [CharZero L]

theorem uniform_pair {d : ℚ} (hd : d ≠ 0) :
    wanted d trial = 0 ∧ wanted d (factor * trial) = factor * trial ∧
    ∀ A ∈ background L d, A (factor * trial) = factor * A trial := by
  have h := (system hd).stable_pair χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i))
    (by decide) (by decide) 0 five four (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [steady hd five (by decide +kernel),steady hd four (by decide +kernel),
    target hd,← background_eq L hd] at h
  exact h

theorem uniform_lower {d : ℚ} (hd : d ≠ 0) (A : Module.End ℚ QMat)
    (ha : A ∈ background L d) :
    (∀ e : ℚ, 0 ≤ e → (Energy.frobenius ℚ KSFull.C).within A (wanted d) e → (2:ℚ)⁻¹ ≤ e) ∧
    ((Energy.frobenius ℚ KSFull.C).within A (wanted d) (2:ℚ)⁻¹ →
      A trial = (2:ℚ)⁻¹ • trial ∧ A (factor * trial) = (2:ℚ)⁻¹ • (factor * trial)) := by
  obtain ⟨c,hc,ht⟩ := factor_similarity
  obtain ⟨h0,h1,h2⟩ := uniform_pair L hd
  let G := Energy.frobenius ℚ KSFull.C
  let T := LinearMap.mulLeft ℚ factor
  exact ⟨fun e => G.lower A (wanted d) T trial trial_ne e c hc ht h0 h1 (h2 _ ha),
    G.at_half A (wanted d) T trial c hc ht h0 h1 (h2 _ ha)⟩

end Actual

end
end KSFinal
