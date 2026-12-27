module

public import LogRank.TwinMinorSpan
public import LogRank.RowCodes
public import LogRank.Growth
import Mathlib.Data.Fintype.Option

/-! A maximal twin minor yields a column partition into at most
r+1 strips of rank at most 2k+1. Sending a column identifier then
works even when the row coordinates in the signed model are real. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ} {f : X → Y → Bool}

namespace TwinMinor

def readCode (v : X → Fin r → ℝ) : (Fin r → ℝ) →ₗ[ℝ] (X → ℝ) :=
  { toFun := fun a x => a ⬝ᵥ v x
    map_add' := fun _ _ => funext fun _ => add_dotProduct _ _ _
    map_smul' := fun _ _ => funext fun _ => smul_dotProduct _ _ _ }

/-- A rank estimate for arbitrary real input coordinates and
arbitrary real coefficient rows, without any Boolean hypothesis. -/
theorem rank_partition (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (M : Matrix X Y ℝ)
    (h : ∀ x y, M x y = ∑ j, A y j * v x j) :
    ∃ t : Y → Option (Fin r), (∀ y p, t y = some p → W.Outside p) ∧
      ∀ i, (M.submatrix id (Subtype.val : {y // t y = i} → Y)).rank ≤ 2*k+1 := by
  choose t ht hs using W.row_in_generators hn
  refine ⟨t,ht,fun i => ?_⟩
  let B := M.submatrix id (Subtype.val : {y // t y = i} → Y)
  let S := Submodule.span ℝ (Set.range (W.generators i))
  have hv : Submodule.span ℝ (Set.range B.col) ≤ S.map (readCode v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,hy⟩,rfl⟩
    have hh : A.row y ∈ S := by
      have ha := hs y
      rw [hy] at ha
      exact ha
    exact Submodule.mem_map.mpr ⟨A.row y,hh,funext fun x => (h x y).symm⟩
  rw [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono hv).trans
    ((Submodule.finrank_map_le _ S).trans (W.generators_rank i))

variable [Fintype X] [Fintype Y]

theorem column_count (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * v x j) :
    Fintype.card (Set.range (Function.swap f)) ≤ (r+1) * 2^(2*k+1) := by
  classical
  obtain ⟨t,_,ht⟩ := W.rank_partition hn v (bitMatrix f) h
  let g (i : Option (Fin r)) (x : X) (y : {y // t y = i}) := f x y
  let B (i : Option (Fin r)) := (Set.range (Function.swap (g i))).toFinset
  have hb (i) : (B i).card ≤ 2^(2*k+1) := by
    unfold B
    rw [Set.toFinset_card]
    exact (column_card (g i)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (ht i))
  have hcov : (Set.range (Function.swap f)).toFinset ⊆ Finset.univ.biUnion B := by
    intro p hp
    obtain ⟨y,rfl⟩ := Set.mem_toFinset.mp hp
    exact Finset.mem_biUnion.mpr ⟨t y,Finset.mem_univ _,Set.mem_toFinset.mpr ⟨⟨y,rfl⟩,rfl⟩⟩
  rw [← Set.toFinset_card]
  apply (Finset.card_le_card hcov).trans
  exact (Finset.card_biUnion_le_card_mul Finset.univ B _ (fun i _ => hb i)).trans (by simp)

theorem computes_real (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * v x j) :
    Computes f (2*k + height r + 2) := by
  have hc : Fintype.card (Set.range (Function.swap f)) ≤ 2^(height r + (2*k+1)) := by
    rw [pow_add]
    exact (W.column_count hn v h).trans (Nat.mul_le_mul_right _ (lt_two_height r))
  rw [show 2*k + height r + 2 = height r + (2*k+1) + 1 by omega]
  exact computes_column_count _ hc

theorem computes (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (code : X → Fin r → Bool)
    (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * (if code x j then 1 else 0)) :
    Computes f (2*k + height r + 2) :=
  W.computes_real hn (fun x j => if code x j then 1 else 0) h

theorem computes_three (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (code : X → Fin r → Bool)
    (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * (if code x j then 1 else 0)) :
    Computes f (3*k + height (r+1) + 2) := by
  obtain ⟨P,he,hd⟩ := W.computes hn code h
  have hm : height r ≤ height (r+1) := height_mono (Nat.le_succ r)
  exact ⟨P,he,by omega⟩

theorem computes_maxOrder (A : Matrix Y (Fin r) ℝ) (code : X → Fin r → Bool)
    (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * (if code x j then 1 else 0)) :
    Computes f (2*maxOrder A + height r + 2) := by
  obtain ⟨W⟩ := maxOrder_attained A
  exact W.computes (maxOrder_no_succ A) code h

omit [Fintype X] in
/-- The Boolean coordinates can always be chosen among actual
columns. All columns, including zero columns, use the same basis. -/
theorem basis_model (f : X → Y → Bool) :
    ∃ (c : Fin (bitMatrix f).rank ↪ Y) (A : Matrix Y (Fin (bitMatrix f).rank) ℝ),
      LinearIndependent ℝ ((bitMatrix f).col ∘ c) ∧
      ∀ x y, bitMatrix f x y = ∑ j, A y j * (if f x (c j) then 1 else 0) := by
  obtain ⟨c,hc,he⟩ := code_columns (bitMatrix f)
  let B := (bitMatrix f).submatrix id c
  have hh (y : Y) : ∃ a, B.mulVecLin a = (bitMatrix f).col y := by
    change (bitMatrix f).col y ∈ B.mulVecLin.range
    rw [Matrix.range_mulVecLin]
    change _ ∈ Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c))
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self y)
  choose a ha using hh
  refine ⟨c,Matrix.of a,hc,fun x y => ?_⟩
  apply (congrFun (ha y) x).symm.trans
  change (∑ j, B x j * a y j) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm (B x j) (a y j)

end TwinMinor
end LogRank
