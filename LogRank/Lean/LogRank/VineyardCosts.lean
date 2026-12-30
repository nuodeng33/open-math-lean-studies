module

public import LogRank.Exposure
public import LogRank.VineyardTensor

/-! A single variational choice of rows. A deletion pays for the rank it removes and for its own quadratic Gram cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



def cost (G : X → X → ℝ) (S : Finset X) :=
  ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2

omit [Fintype X] in
theorem cost_nn (G : X → X → ℝ) (S : Finset X) : 0 ≤ cost G S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype X] in
theorem cost_cut (G : X → X → ℝ) {S B : Finset X} (hb : B ⊆ S) :
    cost G B + cost G (S \ B) ≤ cost G S := by
  let f := fun x => ∑ y ∈ S, G x y ^ 2
  have mono (T : Finset X) (ht : T ⊆ S) : cost G T ≤ ∑ x ∈ T, f x :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  exact (add_le_add (mono B hb) (mono (S \ B) sdiff_subset)).trans_eq
    (by rw [add_comm,sum_sdiff hb]; rfl)

def score (M : Matrix X I ℝ) (G : X → X → ℝ) (r : ℝ) (S : Finset X) : ℝ :=
  16*r*Fintype.card X*S.card - 2*(Fintype.card X:ℝ)^2*scanRank M S - r^2*cost G S

variable {M : Matrix X I ℝ} {G : X → X → ℝ} {S B : Finset X}

def Best (M : Matrix X I ℝ) (G : X → X → ℝ) (r : ℝ) (S : Finset X) : Prop :=
  ∀ T : Finset X, score M G r T ≤ score M G r S

omit [Fintype I] in
theorem best (M : Matrix X I ℝ) (G : X → X → ℝ) (r : ℝ) :
    ∃ S, Best M G r S := by
  obtain ⟨S,_,hs⟩ := exists_max_image univ (score M G r) univ_nonempty
  exact ⟨S,fun T => hs T (mem_univ _)⟩

omit [Fintype I] in
theorem Best.pay (hs : Best M G r S) (hb : B ⊆ S) :
    2*(Fintype.card X:ℝ)^2*((scanRank M S:ℝ) - scanRank M (S \ B)) +
      r^2*cost G B ≤ 16*r*Fintype.card X*B.card := by
  have hh := hs (S \ B)
  have hc : ((S \ B).card:ℝ) = S.card - (B.card:ℝ) := by
    rw [card_sdiff_of_subset hb,Nat.cast_sub (card_le_card hb)]
  unfold score at hh
  rw [hc] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (cost_cut G hb) (sq_nonneg r)]

theorem Best.half [Nonempty X] (hs : Best M G r S)
    (hr : 0 < r) (hm : (M.rank : ℝ) ≤ r)
    (hg : r*cost G univ ≤ 4*(Fintype.card X:ℝ)^2) :
    (Fintype.card X : ℝ) ≤ 2 * S.card := by
  have hh := hs univ
  unfold score at hh
  rw [card_univ] at hh
  have hm' : (scanRank M univ : ℝ) ≤ r :=
    (Nat.cast_le.mpr (M.rank_submatrix_le (Subtype.val : ↥(univ : Finset X) → X) id)).trans hm
  have hp : 0 < (Fintype.card X : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 8*r*(Fintype.card X:ℝ) by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left hm' (sq_nonneg (Fintype.card X:ℝ)),
    mul_le_mul_of_nonneg_left hg hr.le,mul_nonneg (sq_nonneg r) (cost_nn G S),
    mul_nonneg (sq_nonneg (Fintype.card X:ℝ)) (Nat.cast_nonneg (α := ℝ) (scanRank M S)),
    mul_nonneg hr.le (sq_nonneg (Fintype.card X:ℝ))]

end LogRank.Vineyard
