module

public import LogRank.RigidPriceGrowth
import Mathlib.Data.Finset.Powerset

/-! For a full quadratic space, every unordered off-diagonal
product has a coefficient functional annihilating the other products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module

variable {X Y : Type} {s : ℕ} {f : X → Y → Bool}

private abbrev PairIndex (s : ℕ) :=
  Option ↥(powersetCard 2 (univ : Finset (Fin s)))

private def pairs (v : Fin s → X → ℝ) : Matrix (PairIndex s) X ℝ :=
  Matrix.of fun t => match t with
    | none => 1
    | some S => ∏ i ∈ S.val, v i

private def both (i j : Fin s) : PairIndex s → ℝ
  | none => 0
  | some S => if i ∈ S.val ∧ j ∈ S.val then 1 else 0

private def idx {i j : Fin s} (h : i ≠ j) : PairIndex s :=
  some ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩⟩

private theorem pair_read (v : Fin s → X → ℝ) {i j : Fin s} (h : i ≠ j) :
    pairs v (idx h) = v i * v j :=
  prod_pair h

private theorem contains_pairs (c : Fin s → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col)) :
    Halo.degree f 2 ≤ Submodule.span ℝ (Set.range (pairs ((Paths.signed f).col ∘ c)).row) := by
  let v := (Paths.signed f).col ∘ c
  have hv (i : Fin s) : v i * v i = 1 := by
    ext x
    exact (sq (Paths.signed f x (c i))).symm.trans (Angle.sign_square f x (c i))
  have base (y : Y) : (Paths.signed f).col y ∈ Submodule.span ℝ (Set.range v) := by
    unfold v
    rw [hc]
    exact Submodule.subset_span (Set.mem_range_self _)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  have he : (fun x => ∏ i : Fin 2, Paths.signed f x (w i)) =
      (Paths.signed f).col (w 0) * (Paths.signed f).col (w 1) := by
    ext x
    exact Fin.prod_univ_two (fun i => Paths.signed f x (w i))
  change (fun x => ∏ i : Fin 2, Paths.signed f x (w i)) ∈ _
  rw [he]
  apply Halo.mul_span (base (w 1))
  intro j
  rw [mul_comm]
  apply Halo.mul_span (base (w 0))
  intro i
  apply Submodule.subset_span
  by_cases h : j = i
  · rw [h,hv]
    exact ⟨none,rfl⟩
  exact ⟨idx h,pair_read v h⟩

theorem pair_dual [Fintype X] (c : Fin s → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col))
    (h₂ : 1 + s.choose 2 ≤ finrank ℝ (Halo.degree f 2)) {i j : Fin s} (h : i ≠ j) :
    ∃ z : X → ℝ, (1 : X → ℝ) ⬝ᵥ z = 0 ∧
      ∀ k l : Fin s, ((Paths.signed f).col (c k) * (Paths.signed f).col (c l)) ⬝ᵥ z =
        (if k = i then if l = j then 1 else 0 else 0) +
        (if k = j then if l = i then 1 else 0 else 0) := by
  let v := (Paths.signed f).col ∘ c
  have hm : (pairs v).rank = Fintype.card (PairIndex s) := by
    refine le_antisymm (rank_le_card_height _) ?_
    rw [← finrank_span_range_row]
    apply le_trans _ (Submodule.finrank_mono (contains_pairs c hc))
    simpa only [PairIndex,Fintype.card_option,Fintype.card_coe,card_powersetCard,
      card_univ,Fintype.card_fin,Nat.add_comm] using h₂
  obtain ⟨z,hz⟩ := (mulVec_surjective_iff_rank_eq_card.mpr hm) (both i j)
  refine ⟨z,congrFun hz none,?_⟩
  intro k l
  change (v k * v l) ⬝ᵥ z = _
  by_cases hkl : k = l
  · subst l
    have he : v k * v k = 1 := by
      ext x
      exact (sq (Paths.signed f x (c k))).symm.trans (Angle.sign_square f x (c k))
    rw [he,show (1 : X → ℝ) ⬝ᵥ z = 0 from congrFun hz none]
    split_ifs <;> norm_num
    grind
  have ht : (v k * v l) ⬝ᵥ z = both i j (idx hkl) := by
    rw [← pair_read v hkl]
    exact congrFun hz _
  rw [ht]
  simp only [idx,both,mem_insert,mem_singleton]
  split_ifs <;> norm_num
  all_goals grind

end LogRank.Layers
