module

public import LogRank.ShiftHit
public import LogRank.ShiftRows

/-! One subword grid tests all distances between rows of any Boolean matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open ProductGrowth Paths
variable {T : I → Y → Y}

def mismatch (p q : Y → Bool) := univ.filter fun z => p z ≠ q z

@[simp]
theorem mismatch_iff {p q : Y → Bool} {z : Y} :
    z ∈ mismatch p q ↔ p z ≠ q z := by simp [mismatch]

omit [Fintype X] in
theorem pair_mem (f : X → Y → Bool) (a b : X) :
    ind (mismatch (f a) (f b)) ∈ rows f * rows f := by
  have h : ind (mismatch (f a) (f b)) =
      (2:ℝ)⁻¹ • (signed f a * signed f a - signed f a * signed f b) := by
    funext y
    cases ha : f a y <;> cases hb : f b y <;> norm_num [ind,signed,ha,hb]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.mul_mem_mul (mem_rows f a) (mem_rows f a))
    (Submodule.mul_mem_mul (mem_rows f a) (mem_rows f b)))

/-- For every table, one grid controls all pairwise distances. No hypothesis
on the shape of the rows is needed. -/
theorem sparse_difference [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i)) (k : ℕ) (f : X → Y → Bool) :
    ∃ (L : List I) (y : Y), L.length = k ∧
      ∀ a b, (∀ z ∈ grid T L y, f a z = f b z) → f a ≠ f b →
        2^k * (mismatch (f a) (f b)).card < (signed f).rank ^ 2 * Fintype.card Y := by
  rcases isEmpty_or_nonempty X with h|hx
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨List.replicate k i,y,List.length_replicate,fun a => isEmptyElim a⟩
  obtain ⟨x⟩ := hx
  have h1 : (fun _ => (1:ℝ)) ∈ rows f * rows f := by
    rw [← plus_ones f x]
    exact Submodule.mul_mem_mul (mem_rows _ x) (mem_rows _ x)
  obtain ⟨L,y,hl,he⟩ := hit ht hb k _ h1
  refine ⟨L,y,hl,?_⟩
  intro a b hag hne
  have hp : 0 < (mismatch (f a) (f b)).card := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
    exact Finset.card_pos.mpr ⟨z,mismatch_iff.mpr hz⟩
  have hs := he _ (pair_mem f a b) fun z hz => by simp [hag z hz]
  have hdim : dim (rows f * rows f) ≤ (signed f).rank ^ 2 := by
    apply (dim_mul _ _).trans
    rw [dim_rows,sq]
  have hd : 0 < finrank ℝ (rows f * rows f) := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,add_zero,zero_mul] at hs
    exact (by positivity : 0 < 2^k * (mismatch (f a) (f b)).card).not_ge hs
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hd) hp).trans_le
    (hs.trans (Nat.mul_le_mul_right _ hdim))

end LogRank.Translates
