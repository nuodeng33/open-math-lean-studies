module

public import LogRank.TwinMinorCost
public import LogRank.StripLibrary

/-! The exterior labels give a covering by low-rank column strips.
Selected pivot coordinates never have to occur as exterior labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ} {f : X → Y → Bool}

namespace TwinMinor

open scoped Classical in
def labels (W : TwinMinor A k) : Finset (Option (Fin r)) :=
  Finset.univ.filter fun i => ∀ p, i = some p → W.Outside p

theorem labels_card (W : TwinMinor A k) : W.labels.card ≤ r - 2*k + 1 := by
  classical
  let e : Fin k ⊕ Fin k → Option (Fin r) := some ∘ Sum.elim W.left W.right
  have hi : Function.Injective e :=
    Option.some_injective _ |>.comp (W.left.injective.sumElim W.right.injective W.disjoint)
  have hd : Disjoint W.labels (Finset.univ.image e) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    rcases j with j | j
    · exact (h (W.left j) rfl).1 (Set.mem_range_self j)
    exact (h (W.right j) rfl).2 (Set.mem_range_self j)
  have h := Finset.card_le_univ (W.labels ∪ Finset.univ.image e)
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at h
  omega

variable [Fintype X] [Fintype Y]

theorem column_library (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * v x j) :
    Library (Thin (Function.swap f) (2*k+1)) Finset.univ (r - 2*k + 1) := by
  classical
  obtain ⟨t,ht,hr⟩ := W.rank_partition hn v (bitMatrix f) h
  let B (i : Option (Fin r)) := Finset.univ.filter fun y => t y = i
  refine ⟨W.labels.image B,Finset.card_image_le.trans W.labels_card,?_,?_⟩
  · intro S hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    let a (y : ↥(B i)) : {y // t y = i} := ⟨y.val,(Finset.mem_filter.mp y.property).2⟩
    let M := (bitMatrix f).submatrix id (Subtype.val : {y // t y = i} → Y)
    have hsub := (M.rank_submatrix_le id a).trans (hr i)
    unfold Thin
    change (M.submatrix id a).transpose.rank ≤ _
    rwa [Matrix.rank_transpose]
  intro y hy
  have hi : t y ∈ W.labels := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht y⟩
  exact ⟨B (t y),Finset.mem_image_of_mem _ hi,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩

theorem stripLibrary (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * v x j) :
    StripLibrary f (2*k+1) (r - 2*k + 1) :=
  Or.inr (W.column_library hn v h)

theorem computes_exterior (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1)))
    (v : X → Fin r → ℝ) (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * v x j)
    {l : ℕ} (hl : r - 2*k + 1 ≤ 2^l) : Computes f (l+(2*k+2)) := by
  refine (W.stripLibrary hn v h).compute hl (fun U V _ _ g hg => ?_)
  obtain ⟨P,he,hd⟩ := computes_rank_succ g
  exact ⟨P,he,hd.trans (Nat.succ_le_succ hg)⟩

/-- For every table this chooses a common Boolean column code and
a maximal pair. The pair and factorization remain available for
independent bounds on the number of distinct input rows. -/
theorem basis_summary (f : X → Y → Bool) :
    let r := (bitMatrix f).rank
    ∃ (c : Fin r ↪ Y) (A : Matrix Y (Fin r) ℝ) (k : ℕ),
      LinearIndependent ℝ ((bitMatrix f).col ∘ c) ∧
      (∀ x y, bitMatrix f x y = ∑ j, A y j * (if f x (c j) then 1 else 0)) ∧
      Nonempty (TwinMinor A k) ∧ ¬ Nonempty (TwinMinor A (k+1)) ∧
      k+k ≤ r ∧
      Library (Thin (Function.swap f) (2*k+1)) Finset.univ (r-2*k+1) ∧
      Fintype.card (Set.range (Function.swap f)) ≤ (r+1)*2^(2*k+1) ∧
      Computes f (height (r-2*k)+(2*k+2)) := by
  obtain ⟨c,A,hi,he⟩ := basis_model f
  obtain ⟨W⟩ := maxOrder_attained A
  let v := fun x j => if f x (c j) then (1:ℝ) else 0
  have hn := maxOrder_no_succ A
  exact ⟨c,A,_,hi,he,⟨W⟩,hn,W.size,W.column_library hn v he,W.column_count hn v he,
    W.computes_exterior hn v he (lt_two_height _)⟩

end TwinMinor
end LogRank
