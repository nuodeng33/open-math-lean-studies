module

public import LogRank.FlipTestBoard

/-! Large-depth examples remain hard after dense signed perturbations on independently chosen domains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open Nested BlockLift

/-- Both rank inequalities are for the same square. The upper bound
for communication uses only the cover of its 1-cells. -/
theorem severe (ha : 2^44 ≤ a) :
    ∃ F : Fin (2^a) → Fin (2^a) → Bool,
      let r := (commMatrix F).rank
      r ≤ ground (scale a) ∧ height r^2 ≤ 2^44*a ∧
      PolygonXC.Width (bitMatrix F) (ground (scale a)) ∧
      (∀ i, F i i = false) ∧
      Uniform F (ground (scale a)) ∧
      (∀ S T : Finset (Fin (2^a)), 7*2^a ≤ 8*S.card → 7*2^a ≤ 8*T.card →
        ∀ G : ↥S → ↥T → Bool, (commMatrix (Subtable.cut F S T) - commMatrix G).rank ≤ a/2 →
          detCommComplexity G = a+1) ∧
      a+1 ≤ (Nested.base (scale a)+2)*height r+2 ∧
      detCommComplexity F = a+1 := by
  obtain ⟨F,hr,hw,he,hu,hp,hd⟩ := existence ha
  refine ⟨F,hr,?_,hw,he,hu,fun S T hs ht G hc => (hd S T hs ht).signed hc,?_,hp.depth⟩
  · have hs : 2^22 ≤ a.sqrt := Nat.le_sqrt.mpr ha
    have hx := sqrt_scale ha
    have ht : height (ground (scale a)) ≤ 2^22*a.sqrt := by
      rw [height,ground,Nat.log_pow (by decide)]
      unfold Nested.base degree
      omega
    apply (Nat.pow_le_pow_left ((height_mono hr).trans ht) 2).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  · have hc : Covers F true (2^Nested.base (scale a)) := width_covers hw
    have hq := (Panels.one_cover hc).cost_le
    rw [hp.depth,← matrix_eq] at hq
    exact hq

end LogRank.FlipTest
