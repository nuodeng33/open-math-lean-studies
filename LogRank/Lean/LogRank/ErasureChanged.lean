module

public import LogRank.ErasureExact

/-! Exact menu errors in both orientations on the very same perturbed bit table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T B' : Finset Y}

theorem nnz_trans (E : Matrix X Y ℝ) : nnz Eᵀ = nnz E := by
  unfold nnz
  rw [Finset.card_filter,Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun i => rfl)

def changes (f g : X → Y → Bool) :=
  (univ.filter fun p : X × Y => f p.1 p.2 ≠ g p.1 p.2).card

omit [Fintype X] [Fintype Y] in
theorem hit_eq {f g : X → Y → Bool} (x : X) (y : Y)
    (h : (bitMatrix f-bitMatrix g) x y = 0) : f x y = g x y := by
  rw [Matrix.sub_apply,bitMatrix_apply,bitMatrix_apply] at h
  cases hu : f x y <;> cases hv : g x y <;> norm_num [hu,hv] at h <;> rfl

theorem changes_eq (f g : X → Y → Bool) : changes f g = nnz (bitMatrix f-bitMatrix g) := by
  rw [nnz_sub_eq]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  rw [bitMatrix_apply,bitMatrix_apply]
  cases h₁ : f p.1 p.2 <;> cases h₂ : g p.1 p.2 <;> norm_num

theorem Core.changed (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h : q+(4*b+(z+height s*d)) ≤ c) (hd : 0 < d) (hj : 0 < j) (hz : j ≤ 2^z)
    (g : ↥A' → ↥B' → Bool)
    (he : s*changes (block f A' B') g ≤ b*(A'.card*B'.card)) :
    Maximal g d j ∧ Maximal (Function.swap g) d j := by
  let E := bitMatrix (block f A' B')-bitMatrix g
  rw [changes_eq] at he
  have ha : q+1 ≤ c := by
    have := Nat.mul_pos (height_pos s) hd
    omega
  have hf : s*nnz Eᵀ ≤ b*(B'.card*A'.card) := by rw [nnz_trans,Nat.mul_comm B'.card]; exact he
  have hl := hc.no_menu hs ht hx hy ha h E he
  have hr := hc.swap.no_menu ht hs hy hx ha h Eᵀ hf
  exact ⟨maximal_of_forbidden (g := Function.swap g) hr (fun y x => hit_eq x y) hd hj hz,
    maximal_of_forbidden hl (fun x y => hit_eq x y) hd hj hz⟩

end LogRank.Erasure
