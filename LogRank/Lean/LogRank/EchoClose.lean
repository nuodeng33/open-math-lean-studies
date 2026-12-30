module

public import LogRank.EchoMass

/-! All rows of a real score matrix can be compared on one list.
Equal traces give a uniform one-sided error bound on the full domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype Y]

def test (M : Matrix I Y ℝ) (i : I) := univ.filter fun y => 0 < M i y

@[simp] theorem mem_test {M : Matrix I Y ℝ} {i : I} {y : Y} :
    y ∈ test M i ↔ 0 < M i y := by simp [test]

variable [Fintype I]

theorem close [Nonempty Y] (M : Matrix I Y ℝ) (hi : Fintype.card I ≤ 2^r)
    (hs : 0 < s) :
    ∃ z : Fin (length r s) → Y, ∀ i j, tag M z i = tag M z j →
      s*(2*(r+1)) * (test M i \ test M j).card < Fintype.card Y := by
  let B (p : I × I) := test M p.1 \ test M p.2
  have he : Fintype.card (I × I) < 2^(2*r+1) := by
    rw [Fintype.card_prod,pow_succ,two_mul,pow_add]
    have := Nat.mul_le_mul hi hi
    have hh : 0 < 2^r * 2^r := by positivity
    omega
  obtain ⟨z,hz⟩ := hit B (by positivity : 0 < s*(2*(r+1))) he
  refine ⟨z,fun i j h => ?_⟩
  by_contra! hn
  obtain ⟨l,hl⟩ := hz (i,j) hn
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hl
  have hh : l ∈ tag M z i := (mem_tag ..).mpr (mem_test.mp hu)
  erw [h] at hh
  exact hv (mem_test.mpr ((mem_tag ..).mp hh))

omit [Fintype Y] in
theorem misses (g : Y → Bool) (A B : Finset Y) (w : Bool) :
    (A.filter fun y => g y ≠ w).card ≤ (A \ B).card + (B.filter fun y => g y ≠ w).card := by
  refine (card_le_card ?_).trans (card_union_le ..)
  intro y hy
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  by_cases hb : y ∈ B
  · exact mem_union_right _ (mem_filter.mpr ⟨hb,hg⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hb⟩)

end LogRank.Echo
