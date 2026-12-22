module

public import ShiftProfiles.Last

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {P : Route K} {b m r n t h B D : ℕ}
  {A J : Finset ℕ} {W : Space K} {v : ℝ}

omit [CharZero K] in
lemma enough_rank (valid : P.Valid b n) (ht : t ≤ n) (hw : W ≤ P.V t)
    (sub : A ⊆ Finset.range t) (large : deficit t W+B < A.card) :
    0 < finrank K W ∧ W ≠ ⊥ := by
  have dim := ((history_bound (valid.history ht)).mono hw).le
  have count := Finset.card_le_card sub
  rw [Finset.card_range] at count
  unfold deficit at large
  have pos : 0 < finrank K W := by omega
  exact ⟨pos,fun he => by rw [he,finrank_bot] at pos;omega⟩

/-- If a subspace falls below a prescribed level, a surviving gate
has two predecessor subspaces with the advertised total codimension. -/
theorem branch (valid : P.Valid b n) (hn : n ≤ m) (ht : t ≤ n)
    (hw : W ≤ P.V t) (sub : A ⊆ Finset.range t)
    (large : deficit t W+B < A.card) (pay : D*(m+2+B) ≤ B*B) (pos : 0 < B)
    (le : h ≤ r) (scale : v ≤ (D:ℝ)*((h:ℝ)+1)) (low : score W r < v) :
    ∃ i ∈ A, ∃ U V, Split P W i r h (prior A i).card (P.loss ⊤ i+B) U V := by
  obtain ⟨J,ord,dim⟩ := choose_order valid ht hw
  obtain ⟨x,Γ,rows⟩ := make_rows ord
  obtain ⟨F,sel⟩ := anchors h h x (pool J t)
  have fw := ((history_bound (valid.history ht)).mono hw).finite
  have nz := (enough_rank valid ht hw sub large).2
  have few : F.card < D+1 := by
    exact_mod_cast anchors_small rows fw sel le nz scale low
  obtain ⟨E,fee,split⟩ := exceptions valid hn ht hw ord rows sel (by omega : F.card ≤ D)
    pay pos le
  unfold deficit at large
  obtain ⟨i,hi,mem,out,count⟩ := last_row (J := J) (E := E) sub (by omega)
  obtain ⟨U,V,s⟩ := split i mem out
  exact ⟨i,hi,U,V,s.left,s.right,s.one.trans (Nat.add_le_add_right count _),
    s.two.trans (Nat.add_le_add_right count _),
    s.total.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 count) _),s.score_le⟩

end
end MultiplicationBudget.ShiftProfiles
