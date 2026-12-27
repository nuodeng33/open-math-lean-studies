module

public import LogRank.MaskDiscount

/-! A single strip supplies a one-dimensional choice on each side.
Even that choice must continue to be useful after the deletions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Matrix Finset
variable {X : Type} [Fintype X] {U A D : Finset X} {g : X → X → Bool} {h a : ℕ}

theorem intersects [Nonempty X] (hu : Fintype.card X ≤ 2^a*U.card)
    (ht : a+1 ≤ toll h) (ha : Almost A (2^toll h)) : ∃ x ∈ A, x ∈ U := by
  classical
  by_contra! he
  have hs : U ⊆ univ \ A := fun x hx => mem_sdiff.mpr ⟨mem_univ x,fun h => he x h hx⟩
  have hb := card_le_card hs
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hb
  have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ht) hb
  rw [pow_succ,Nat.mul_right_comm] at hx
  have := Fintype.card_pos (α := X)
  unfold Almost at ha
  omega

open scoped Classical in
def tag (U : Finset X) : Matrix X X ℝ :=
  Matrix.vecMulVec (fun x => if x ∈ U then 1 else 0) (fun _ => 1)

theorem tag_small (U : Finset X) : (tag U).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _

theorem tag_upper (g : X → X → Bool) (U A D : Finset X) (hu : U.Nonempty) :
    let l := (Subtype.val : ↥A → X)
    let r := (Subtype.val : ↥D → X)
    let N := (tag U).submatrix l r
    (times ((bitMatrix g).submatrix l r) N).rank ≤ (bitMatrix (strip g U)).rank * N.rank := by
  classical
  intro l r N
  let u₀ := hu.choose
  let j (i : ↥A) : ↥U := if ht : i.val ∈ U then ⟨i.val,ht⟩ else ⟨u₀,hu.choose_spec⟩
  have he : times ((bitMatrix g).submatrix l r) N =
      times ((bitMatrix (strip g U)).submatrix j r) N := by
    ext x y
    by_cases hx : x.val ∈ U
    · simp only [times,of_apply,submatrix_apply,j,dite_eq_left hx]
      rfl
    have hz : N x y = 0 := by simp [N,l,tag,vecMulVec,hx]
    simp [times,hz]
  rw [he]
  exact (upper _ _).trans (Nat.mul_le_mul_right _ (Matrix.rank_submatrix_le _ _ _))

theorem strip_discount [Nonempty X] (hr : 3 ≤ (bitMatrix g).rank)
    (hu : Fintype.card X ≤ 2^a*U.card) (hh : a+1 ≤ h)
    (hx : Thin g (((bitMatrix g).rank+1)/2) U) : Discount g h := by
  classical
  have hp : 0 < h := by omega
  have ht : a+1 ≤ toll h := hh.trans (by
    unfold toll
    have hd := Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    rw [pow_one] at hd
    omega)
  have hb : 64 ≤ budget h := Nat.le_mul_of_pos_right _ (pow_pos hp _)
  have hy : dim (space (tag U)) ≤ 2^capacity h := by
    rw [space_rank]
    exact (tag_small _).trans (Nat.two_pow_pos _)
  refine ⟨space (tag U),space (tag U)ᵀ,hy,?_,?_⟩
  · rw [space_rank,rank_transpose,← space_rank]
    exact hy
  intro A D ha hd l r
  let N := (tag U).submatrix l r
  obtain ⟨x,hA,hU⟩ := intersects hu ht ha
  have hD : D.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right
    (Fintype.card_pos.trans_le (almost_half hd (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ toll h by omega)))))
  obtain ⟨y,hy⟩ := hD
  have hm : N.rank ≤ 1 := (Matrix.rank_submatrix_le _ _ _).trans (tag_small _)
  refine ⟨N,entry_pos (x := ⟨x,hA⟩) (y := ⟨y,hy⟩) (by simp [N,l,tag,vecMulVec,hU]),
    space_sub _ l r,space_sub (tag U)ᵀ r l,Encoded.of_dim ?_,Encoded.of_dim ?_,?_⟩
  · rw [space_rank]; omega
  · rw [space_rank,rank_transpose]; omega
  have hl := tag_upper g U A D ⟨x,hU⟩
  have hk : budget h*(bitMatrix (strip g U)).rank + 4*(bitMatrix g).rank ≤
      budget h*(bitMatrix g).rank := by
    unfold Thin at hx
    nlinarith only [Nat.mul_le_mul_left (budget h)
        (show 2*(bitMatrix (strip g U)).rank ≤ (bitMatrix g).rank+1 by omega),
      Nat.mul_le_mul_right (bitMatrix g).rank hb, Nat.mul_le_mul_left (budget h) hr, hr]
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left (budget h) hl) _).trans
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hk

end LogRank.Masking
