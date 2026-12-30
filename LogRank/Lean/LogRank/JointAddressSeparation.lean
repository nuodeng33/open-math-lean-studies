module

public import LogRank.JointAddressGrowth

/-! Uniform local obstruction for every spread exponent below log₂ 3 and every polynomial mask budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

/-- A polylogarithmic protocol, yet even a fresh pair of masks on a
large enough subrectangle cannot attain any prescribed polynomial budget.
The exponents on the budget and the retained fractions are independent. -/
theorem separation {p v : ℕ} (hp : 2^p < 3^v) (a c t N : ℕ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (f : X → Y → Bool) (b : ℕ),
      N ≤ (commMatrix f).rank ∧
      a * height (commMatrix f).rank ^ p < b ^ v ∧
      b ≤ detCommComplexity f ∧
      detCommComplexity f + 1 ≤ 1300 * (b+1) ∧
      detCommComplexity f + 1 ≤ height (commMatrix f).rank ^ 2 ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k ≤ c * height (commMatrix f).rank ^ t, ∀ q ≤ b,
        Resists f k q ∧ ¬ ProductRate.Patch f k q := by
  obtain ⟨m,_,hl⟩ := eventually_loss hp a
  obtain ⟨l,_,hu⟩ := eventually_masks c t
  let h := m+l+8+N
  have hh : 8 ≤ h := by unfold h; omega
  have hx : h ≤ h^2 := Nat.le_self_pow (by decide) h
  have hn : 8 ≤ h^2 := hh.trans hx
  have hh' : 1 ≤ h := by omega
  have hn' : 1 ≤ h^2 := by omega
  have hs := scale hn hh' hx
  refine ⟨Row (h^2) h,Col (h^2) h,inferInstance,inferInstance,
    exampleTable (h^2) h,loss (h^2) h,?_,hl h (by unfold h; omega),hs.1,hs.2,
    square hn' hh',SlotMix.every (computes_min _),?_⟩
  · have he : h ≤ 66*h^2*h*2^h := (Nat.le_mul_of_pos_left _ (by positivity :
      0 < 66*h^2)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact (show N ≤ h by unfold h; omega).trans
      (he.trans (Nat.lt_two_pow_self.le.trans (rank_min hn' h)))
  intro k hk q hq
  have hv := (resist hn hh' hx (hk.trans (hu h (by unfold h; omega)))).mono hq
  exact ⟨hv,hv.no_patch⟩

end LogRank.JointAddress
