module

public import ShiftProfiles.Split

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule
open Variations.Route

variable {K : Type} [Field K] [CharZero K] {P : Route K} {b m r n t i h B D : ℕ}
  {A J : Finset ℕ} {W : Space K} {x : ℕ → K[X]} {Γ : ℕ → Finset K}

lemma few_large {f : ℕ → ℕ} (cost : ∑ i ∈ Finset.range n, f i ≤ m) :
    ((Finset.range n).filter fun i => B < f i).card*B ≤ m := by
  let H := (Finset.range n).filter fun i => B < f i
  calc
    H.card*B = ∑ _i ∈ H, B := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ H, f i := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ ≤ m := cost

theorem exceptions (valid : P.Valid b n) (hn : n ≤ m) (ht : t ≤ n)
    (hw : W ≤ P.V t) (ord : ordered P W t J)
    (rows : Rows P W t J x Γ) (sel : Anchors h h x (pool J t) A)
    (small : A.card ≤ D) (pay : D*(m+2+B) ≤ B*B) (pos : 0 < B)
    (le : h ≤ r) :
    ∃ E : Finset ℕ, E.card ≤ B ∧ ∀ i ∈ pool J t, i ∉ E →
      ∃ U V, Split P W i r h (prior J (i+2)).card (P.loss ⊤ i+B) U V := by
  classical
  let F := A.biUnion Γ
  have fc : F.card ≤ A.card*(m+2) := by
    have size : J.card ≤ m+2 := by
      have sub := Finset.card_le_card ord.sub
      rw [Finset.card_range] at sub
      omega
    calc
      F.card ≤ ∑ i ∈ A, (Γ i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ A, (m+2) := Finset.sum_le_sum fun j hj =>
        (rows.cost j (sel.sub hj)).trans ((Finset.card_filter_le ..).trans size)
      _ = A.card*(m+2) := by rw [Finset.sum_const,smul_eq_mul]
  let S := Route.restrict ⊤ F
  let H := (Finset.range n).filter fun i => B < P.penalty S ⊤ i
  have high : H.card*B ≤ A.card*(m+2) :=
    (few_large (B := B) (valid.restrict_total top_finite F)).trans fc
  refine ⟨A ∪ H,?_,?_⟩
  · refine (Finset.card_union_le ..).trans ?_
    apply Nat.le_of_mul_le_mul_right _ pos
    have total := (Nat.mul_le_mul_right (m+2+B) small).trans pay
    rw [Nat.add_mul]
    rw [Nat.mul_add] at total
    omega
  intro i mem out
  have lt := (pool_mem.mp mem).1.trans_le ht
  obtain ⟨na,nh⟩ := not_or.mp (mt Finset.mem_union.mpr out)
  have cheap : P.penalty S ⊤ i ≤ B := Nat.le_of_not_gt fun bad =>
    nh (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,bad⟩)
  have fix : ∀ d ∈ S, ∀ j ∈ A, ∀ a ∈ Γ j, d a = 0 :=
    fun _ hd j hj _ ha => (restrict_mem.mp hd).2 _ (Finset.mem_biUnion.mpr ⟨j,hj,ha⟩)
  obtain ⟨U,V,s⟩ := split_at valid ht hw ord rows sel (restrict_finite top_finite F).1
    fix mem na le
  have fee : P.loss S i ≤ P.loss ⊤ i+B := by unfold penalty at cheap;omega
  exact ⟨U,V,s.left,s.right,s.one.trans (Nat.add_le_add_left fee _),
    s.two.trans (Nat.add_le_add_left fee _),s.total.trans (Nat.add_le_add_left fee _),s.score_le⟩

end
end MultiplicationBudget.ShiftProfiles
