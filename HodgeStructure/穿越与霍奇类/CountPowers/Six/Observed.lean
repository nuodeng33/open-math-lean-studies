import ThreeSigns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SixRows

variable {I G : Type*} [Group G] [Fintype I]

def response (χ : I → Binary G) (a : I → ℤ) (g : G) : ℤ :=
  ∑ i, a i * (χ i).read g

def cost (a : I → ℤ) : ℕ := ∑ i, (a i).natAbs

def orientation (a : I → ℤ) (i : I) : ℤ := if a i < 0 then -1 else 1

theorem upper (χ : I → Binary G) (a : I → ℤ) (g : G) :
    response χ a g ≤ (cost a : ℤ) := by
  unfold response cost
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (χ i).choices g with h|h <;> rw [h] <;> simp <;> omega

theorem opposite (χ : I → Binary G) (a : I → ℤ) (g : G) :
    -(cost a : ℤ) ≤ response χ a g := by
  unfold response cost
  rw [Nat.cast_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases (χ i).choices g with h|h <;> rw [h] <;> simp <;> omega

theorem bound (χ : I → Binary G) (a : I → ℤ) (g : G) :
    (response χ a g).natAbs ≤ cost a := by
  have hx := upper χ a g
  have hy := opposite χ a g
  omega

theorem direct {χ : I → Binary G} (hf : FreeSigns χ) (a : I → ℤ) :
    ∃ g, response χ a g = (cost a : ℤ) := by
  have ho : Signs (orientation a) := by
    intro i
    unfold orientation
    split <;> simp
  obtain ⟨g,hg⟩ := hf _ ho
  refine ⟨g,?_⟩
  unfold response cost
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hg,orientation]
  split <;> simp <;> omega

theorem measuresAll {χ : I → Binary G} {a : I → ℤ} {g : G}
    (he : response χ a g = (cost a : ℤ)) :
    ∀ i, a i * (χ i).read g = ((a i).natAbs : ℤ) := by
  have h (i : I) (_ : i ∈ Finset.univ) : a i * (χ i).read g ≤ ((a i).natAbs : ℤ) := by
    rcases (χ i).choices g with e|e <;> rw [e] <;> simp <;> omega
  unfold response cost at he
  rw [Nat.cast_sum] at he
  intro i
  exact (Finset.sum_eq_sum_iff_of_le h).mp he i (Finset.mem_univ i)

theorem invertTest {χ : I → Binary G} (ho : AllOdd χ) (a : I → ℤ) (g : G) :
    ∃ g', response χ a g' = -response χ a g := by
  obtain ⟨c,hc⟩ := ho
  refine ⟨c*g,?_⟩
  simp only [response, Binary.mult,hc,neg_one_mul,mul_neg,Finset.sum_neg_distrib]

theorem freedom {χ : I → Binary G} (ho : AllOdd χ) :
    FreeSigns χ ↔ ∀ a, ∃ g, (response χ a g).natAbs = cost a := by
  constructor
  · intro hf a
    obtain ⟨g,hg⟩ := direct hf a
    exact ⟨g,by rw [hg];simp⟩
  · intro all s hs
    obtain ⟨g,hg⟩ := all s
    have ht : ∃ h, response χ s h = (cost s : ℤ) := by
      obtain ⟨g',hg'⟩ := invertTest ho s g
      by_cases hz : response χ s g < 0
      · exact ⟨g',by omega⟩
      · exact ⟨g,by omega⟩
    obtain ⟨h,hh⟩ := ht
    refine ⟨h,fun i => ?_⟩
    have e := measuresAll hh i
    rcases hs i with hi|hi <;> simp [hi] at e ⊢ <;> omega

end SixRows
