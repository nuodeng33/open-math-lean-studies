module

public import LogRank.CompatibleSquare

/-! Choose distinct column positions in a shorter list without
losing density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {g m k n : ℕ}

omit [Fintype Y] in
theorem take_heavy (w : Y → ℕ) (B : Finset Y) (hg : g ≤ B.card)
    (he : B.card * m ≤ k * ∑ i ∈ B, w i) :
    ∃ V ⊆ B, V.card = g ∧ g*m ≤ k * ∑ i ∈ V, w i := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases hg.eq_or_lt with h|h
    · exact ⟨B,Subset.rfl,h.symm,h.symm ▸ he⟩
    obtain ⟨i,hi,hl⟩ := B.exists_min_image w (card_pos.mp ((Nat.zero_le _).trans_lt h))
    have hh : B.erase i ⊂ B := erase_ssubset hi
    have h₀ : g ≤ (B.erase i).card := by rw [card_erase_of_mem hi]; omega
    have h' : (B.erase i).card*m ≤ k * ∑ j ∈ B.erase i, w j := by
      rcases le_total m (k*w i) with hm|hm
      · rw [Finset.mul_sum]
        simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := B.erase i)
          (fun j hj => hm.trans (Nat.mul_le_mul_left k (hl j (mem_erase.mp hj).2)))
      rw [← sum_erase_add _ _ hi,mul_add] at he
      rw [show B.card = (B.erase i).card + 1 by rw [card_erase_of_mem hi]; omega,
        Nat.add_mul,Nat.one_mul] at he
      omega
    obtain ⟨V,hv,hc,he'⟩ := ih _ hh h₀ h'
    exact ⟨V,hv.trans hh.1,hc,he'⟩

open scoped Classical in
def markedCount (f : X → Y → Bool) (Q : X → Y → Prop) (i : Y) :=
  (univ.filter fun x => f x i = true ∧ Q x i).card

def total (f : X → Y → Bool) (Q : X → Y → Prop) :=
  ∑ i, markedCount f Q i

theorem count_marks (f : X → Fin g → Bool) (Q : X → Fin g → Prop) :
    total f Q = ∑ x, (marks f Q x).card := by
  classical
  unfold total markedCount marks
  conv => lhs; arg 2; ext i; rw [← Nat.cast_id (filter _ _).card,← sum_boole]
  conv => rhs; arg 2; ext i; rw [← Nat.cast_id (filter _ _).card,← sum_boole]
  exact sum_comm

theorem dense_columns {f : X → Y → Bool} {Q : X → Y → Prop}
    (hg : g ≤ Fintype.card Y) (he : Fintype.card Y * m ≤ k * total f Q) :
    ∃ w : Fin g ↪ Y, g*m ≤ k * ∑ x,
      (marks (fun x i => f x (w i)) (fun x i => Q x (w i)) x).card := by
  classical
  obtain ⟨V,_,hV,h⟩ := take_heavy (g:=g) (m:=m) (k:=k) (markedCount f Q) univ (by rwa [card_univ])
    (by rw [card_univ]; exact he)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥V = g by simpa using hV)).symm
  refine ⟨e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩,?_⟩
  rw [← count_marks,total]
  rw [← sum_coe_sort] at h
  apply h.trans
  apply le_of_eq
  exact congrArg (k * ·) (Fintype.sum_equiv e.symm _ _ (fun i => by
    simp only [markedCount,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply,Function.Embedding.coeFn_mk]))

end LogRank.Angle
