module

public import LogRank.SampleSections
public import LogRank.RankDrop

/-! Either a fixed row witness has large rank, or many random
rank-deficient lists yield a large strip against the full column set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample
open Finset Matrix
variable {X Y : Type} {r n C D : ℕ}

def train (e : Fin n ↪ Fin r) : Finset (Fin r) := (univ.map e)ᶜ

theorem train_iff (e : Fin n ↪ Fin r) (i : Fin r) :
    i ∈ train e ↔ i ∉ Set.range e := by
  simp [train,Set.mem_range]

theorem train_card (e : Fin n ↪ Fin r) : (train e).card = r-n := by
  rw [train,card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]

def learned (M : Matrix X Y ℝ) (e : Fin n ↪ Fin r) (a : Fin r → X) :
    Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ (Set.range (fun i : ↥(train e) => M.row (a i)))

theorem learned_eq (M : Matrix X Y ℝ) (e : Fin n ↪ Fin r)
    (a b : Fin r → X) (h : ∀ i ∉ Set.range e, a i = b i) :
    learned M e a = learned M e b := by
  have he : (fun i : ↥(train e) => M.row (a i)) =
      fun i : ↥(train e) => M.row (b i) := by
    funext i
    rw [h i ((train_iff _ _).mp i.property)]
  rw [learned,learned,he]

theorem learned_drop [Finite Y] (M : Matrix X Y ℝ) (a : Fin r → X)
    (h : (M.submatrix a id).rank + n ≤ r) :
    ∃ e : Fin n ↪ Fin r, ∀ i, M.row (a (e i)) ∈ learned M e a := by
  let N := (M.submatrix a id).transpose
  obtain ⟨c,_,hc⟩ := code_columns N
  let W := univ.map c
  have hw : W.card+n ≤ r := by
    rw [show W.card = N.rank by rw [show W = univ.map c by rfl,card_map,
      card_univ,Fintype.card_fin],show N.rank = _ from rank_transpose _]
    exact h
  obtain ⟨e,he⟩ := positions W hw
  have hs : Submodule.span ℝ (Set.range (N.col ∘ c)) ≤ learned M e a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : c j ∈ train e := by
      apply (train_iff _ _).mpr
      rintro ⟨i,hij⟩
      apply he i
      rw [hij]
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    exact Submodule.subset_span ⟨⟨_,hj⟩,rfl⟩
  rw [hc] at hs
  exact ⟨e, fun i => hs (Submodule.subset_span ⟨e i,rfl⟩)⟩

theorem frequent_drop [Fintype X] [Nonempty X] [Fintype Y] (M : Matrix X Y ℝ)
    (hn : 0 < n) (S : Finset (Fin r → X)) (hs : Fintype.card X^r ≤ C*S.card)
    (hc : C*r^n ≤ D^n) (hl : ∀ a ∈ S, (M.submatrix a id).rank+n ≤ r) :
    ∃ A : Finset X, Fintype.card X ≤ D*A.card ∧
      (M.submatrix (Subtype.val : ↥A → X) id).rank ≤ r-n := by
  classical
  have hp : S.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos Fintype.card_pos).trans_le hs))
  obtain ⟨e,U,_,hu,hfit⟩ := fix_code S hp
    (fun e : Fin n ↪ Fin r => fun a => ∀ i, M.row (a (e i)) ∈ learned M e a)
    (fun a ha => learned_drop M a (hl a ha))
  have hx := hs.trans (Nat.mul_le_mul_left _ hu)
  rw [← mul_assoc] at hx
  obtain ⟨x,V,hv,hv'⟩ := leave e U hx
  let A := univ.filter fun z : X => M.row z ∈ learned M e x
  refine ⟨A,product_lower hn _ V hv
    ((Nat.mul_le_mul_left _ (card_emb_le _ _)).trans hc) ?_,?_⟩
  · intro v h i
    obtain ⟨a,ha,hav,he⟩ := hv' v h
    rw [← hav]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change M.row (a (e i)) ∈ learned M e x
    rw [← learned_eq M e a x he]
    exact hfit a ha i
  let N := M.submatrix (fun i : ↥(train e) => x i) id
  have hh : Submodule.span ℝ (Set.range (M.submatrix (Subtype.val : ↥A → X) id).row) ≤
      Submodule.span ℝ (Set.range N.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact (mem_filter.mp z.property).2
  have hm := Submodule.finrank_mono hh
  rw [finrank_span_range_row,finrank_span_range_row] at hm
  exact hm.trans (N.rank_le_card_height.trans
    ((Fintype.card_coe _).trans (train_card e)).le)

end LogRank.Sample
