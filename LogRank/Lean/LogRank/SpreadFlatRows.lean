module

public import LogRank.SpreadWords

/-! Orthogonality of distinct normalized row patterns on the containing affine set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

variable {C L S : Finset (Word X)} {c : Word X}

def key (C : Finset (Word X)) (c : Word X) (x : X) (z : C) := c x + z.val x

omit [Fintype X] in
theorem orthogonal (hc : c ∈ C) (hl : C ⊆ L) (hf : Flat L) {x y : X}
    (hne : key C c x ≠ key C c y) :
    ∑ z ∈ L, sgn (z x) * sgn (z y) = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  let t := c + a.val
  have ht : sgn (t x) * sgn (t y) = -1 := sgn_ne ha
  let F (z : Word X) := sgn (z x) * sgn (z y)
  have hp (z : Word X) (hz : z ∈ L) : t+z ∈ L := by
    change c+a.val+z ∈ L
    rw [add_assoc]
    exact hf.2 _ (hl hc) _ (hl a.property) _ hz
  have hs : ∑ z ∈ L, F z = ∑ z ∈ L, F (t+z) := by
    symm
    refine sum_bij (fun z _ => t+z) hp (fun _ _ _ _ h => add_left_cancel h) ?_
      (fun _ _ => rfl)
    exact fun z hz => ⟨t+z,hp z hz,cancel2 (binary_word X) _ _⟩
  have he (z : Word X) : F (t+z) = -F z := by
    simp only [F,Pi.add_apply,sgn_add]
    rw [mul_mul_mul_comm,ht,neg_one_mul]
  simp_rw [he,sum_neg_distrib] at hs
  change ∑ z ∈ L, F z = 0
  linarith only [hs]

theorem key_count (hc : c ∈ C) (hs : C ⊆ S) (hl : C ⊆ L) (hf : Flat L) :
    Fintype.card (Set.range (key C c)) * C.card ≤ width S * L.card := by
  let x := representative (key C c)
  let W (a : Set.range (key C c)) (z : Word X) := sgn (z (x a))
  have ho (a b : Set.range (key C c)) (hab : a ≠ b) :
      ∑ z ∈ L, W a z * W b z = 0 := by
    apply orthogonal hc hl hf
    unfold x
    rw [representative_apply (key C c) a,representative_apply (key C c) b]
    exact fun h => hab (Subtype.ext h)
  refine le_trans (orthogonal_price W hl (fun _ _ => sgn_sq _) ho
    (pull x (space S)) ?_) (Nat.mul_le_mul_right _ (dim_pull x _))
  exact fun z hz => ⟨_,column (hs hz),rfl⟩

end LogRank.Spread
