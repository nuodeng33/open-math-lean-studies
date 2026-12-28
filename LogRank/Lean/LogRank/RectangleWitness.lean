module

public import LogRank.LocalMaskCost

/-! An entire monochromatic rectangle can be certified with one
real coordinate. This gives the easy direction of the equivalence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {f : X → Y → Bool} {u m : ℕ}

abbrev tiny := words (Fin 1) 2

theorem tiny_norm : (fun _ : tiny => (1:ℝ)) ⬝ᵥ (fun _ => 1) = 2 := by
  rw [dotProduct,Fintype.sum_sigma,Fin.sum_univ_two]
  simp
  norm_num

omit [Fintype X] in
theorem tiny_value (z : X → Fin 1 → ℝ) (i x : X) :
    (features z 1 x 2 *ᵥ (fun _ => (1:ℝ))) i = 1 + (z i 0 - z x 0) := by
  rw [mulVec,dotProduct,Fintype.sum_sigma,Fin.sum_univ_two]
  simp [features]

open scoped Classical in
def letter (U : Finset X) (i : X) (_ : Fin 1) : ℝ := if i ∈ U then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem tiny_mask {b : Bool} {U : Finset X} {V : Finset Y} {x : X} {y : Y}
    (hu : 1 ≤ u) (hx : x ∈ U) (hy : y ∈ V)
    (he : ∀ i ∈ U, ∀ j ∈ V, f i j = b) :
    Cheap u f (letter U) x y := by
  classical
  refine ⟨2,fun _ => 1,?_,?_,?_⟩
  · rw [tiny_norm]
    linarith only [show (1:ℝ) ≤ u by exact_mod_cast hu]
  · simp [tiny_value]
  intro i hi
  have hh : i ∉ U := fun h => hi ((he i h y hy).trans (he x hx y hy).symm)
  simp [tiny_value,letter,hx,hh]

theorem rich_of_rectangle {b : Bool} {U : Finset X} {V : Finset Y} (hu : 1 ≤ u)
    (ht : Fintype.card X * Fintype.card Y ≤ 2^u * (U.card*V.card))
    (he : ∀ i ∈ U, ∀ j ∈ V, f i j = b) : Rich u f := by
  classical
  refine ⟨1,letter U,Nat.one_le_pow _ _ (by decide),fun i => ?_,?_⟩
  · have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
    by_cases h : i ∈ U
    · simpa [letter,dotProduct,h] using hu'
    simp [letter,dotProduct,h]
  apply ht.trans
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
  unfold population
  apply le_trans _ (sum_le_sum_of_subset (subset_univ V))
  apply sum_le_sum
  intro y hy
  exact card_le_card (fun x hx => mem_filter.mpr
    ⟨mem_univ _,tiny_mask hu hx hy he⟩)

theorem rich_of_short (hf : Computes f m) (hu : m < u) : Rich u f := by
  obtain ⟨U,_,V,_,_,_,ha,b,hh⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^m+2^m)
      (hf.covers false) (hf.covers true) univ univ
  rw [card_univ,card_univ,← Nat.mul_two,← pow_succ] at ha
  exact rich_of_rectangle (by omega) (ha.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu))) hh

end LogRank.Angle
