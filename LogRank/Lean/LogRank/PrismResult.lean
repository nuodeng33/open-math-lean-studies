module

public import LogRank.PrismTrace

/-! A high-cost affine restriction of an arbitrary Boolean XOR problem whose actual spectrum expands even after postselection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

theorem Expands.uniform {S : Finset G} (h : Expands S k) (hs : S.Nonempty)
    (q : Law G) :
    ((k:ℝ)+1) * Fork.loss (uniformOn S hs) q ≤
      6172 * (log (2*(S.card:ℝ)) + H q) := by
  have hc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hm (x : G) : (S.card:ℝ) * (uniformOn S hs).val x ≤ 1 := by
    by_cases hx : x ∈ S
    · rw [uniform_mem hs hx,mul_inv_cancel₀ hc.ne']
    simp [uniformOn,hx]
  have ht := h (uniformOn S hs) q S.card (uniform_support hs).subset hc.le hm
  rwa [mul_left_comm,mul_comm 6172,mul_assoc (S.card:ℝ),mul_le_mul_iff_right₀ hc] at ht

theorem hard (f : Cube n → Bool) (k : ℕ) (hr : (commMatrix (table f)).rank ≤ r) :
    ∃ (s : Cube n) (A : Cube n →ₗ[ZMod 2] Cube n),
      Fintype.card (LinearMap.ker A) ≤ 2 ^ allowance k r ∧
      (commMatrix (table (branch f s A))).rank ≤ (commMatrix (table f)).rank ∧
      detCommComplexity (table f) ≤
        detCommComplexity (table (branch f s A)) + 2 * allowance k r ∧
      Expands (spec (branch f s A)) k := by
  rw [← spec_rank] at hr
  obtain ⟨s,A,hc,he,ht⟩ := (tree_bound k (height r) f (height_mono hr)).cost
  exact ⟨s,A,hc,rank_restrict f s A,ht,he⟩

/-- The two subsets and their sizes can depend on the actual leaf. -/
theorem rich (f : Cube n → Bool) (k : ℕ) (hr : (commMatrix (table f)).rank ≤ r) :
    ∃ (s : Cube n) (A : Cube n →ₗ[ZMod 2] Cube n),
      let g := branch f s A
      let t := (commMatrix (table g)).rank
      Fintype.card (LinearMap.ker A) ≤ 2 ^ allowance k r ∧ t ≤ r ∧
      detCommComplexity (table f) ≤ detCommComplexity (table g) + 2 * allowance k r ∧
      (∀ (hs : (spec g).Nonempty) (q : Law (Cube n)),
        ((k:ℝ)+1) * Fork.loss (uniformOn (spec g) hs) q ≤
          6172 * (log (2*(t:ℝ)) + H q)) ∧
      ∀ U B : Finset (Cube n), U ⊆ spec g → U.Nonempty → B.Nonempty →
        ((k:ℝ)+1) * ((U.card:ℝ) * (log (U.card:ℝ) + log (B.card:ℝ) -
          log ((sums U B).card:ℝ))) ≤
        6172 * (t:ℝ) * (log (2*(t:ℝ)) + log (B.card:ℝ)) := by
  obtain ⟨s,A,hc,ht,hd,he⟩ := hard f k hr
  refine ⟨s,A,hc,ht.trans hr,hd,?_,?_⟩
  · intro hs q
    simpa only [spec_rank] using he.uniform hs q
  intro U B hu hU hB
  simpa only [spec_rank] using he.sumset hu hU hB

end LogRank.Prism
