module

public import LogRank.MailBookCover

/-! A target-specific encoder can transmit a single desired bit.
With no reply bits there is only one encoder, so adaptivity gives no improvement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mail

open Finset StructureCompetition LogRankConjecture
open scoped Classical
variable {X Y : Type} {a b j n r : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] [Nonempty X]

theorem book_inf (f : X → Y → Bool) (hb : 1 ≤ b) :
    W_inf (answers Y b) (rows f) = 0 := by
  obtain ⟨_,⟨x,rfl⟩,he,_⟩ := exists_max_infDist_globalClosure (answers Y b)
    (rows_compact f) (rows_nonempty f)
  rw [← he]
  apply Metric.infDist_zero_of_mem
  apply subset_closure
  have hn : 1 < 2^b := Nat.one_lt_pow (by omega) (by decide)
  let e : Encoder Y b := fun y => if f x y then ⟨1,hn⟩ else ⟨0,by omega⟩
  refine Set.mem_iUnion.mpr ⟨e,fun i => (i.val : ℝ),?_⟩
  funext y
  cases h : f x y <;> simp [Function.comp,e,Matrix.row_apply,bitMatrix_apply,h]

theorem book_no_bits (f : X → Y → Bool) :
    W (answers Y 0) (rows f) 1 = W_inf (answers Y 0) (rows f) := by
  apply le_antisymm _ (W_inf_le_W _ (rows_compact f) (rows_nonempty f)
    (answers_nonempty _ _) le_rfl)
  apply (W_le_iff_closed_nbhd_cover _ (rows_compact f) (rows_nonempty f) le_rfl _).mpr
  let e : Encoder Y 0 := fun _ => ⟨0,by decide⟩
  have hL : globalClosure (answers Y 0) = closedAttainable (answers Y 0) e := by
    unfold globalClosure closedAttainable
    congr 1
    apply Set.Subset.antisymm
    · intro u hu
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hu
      have he : p = e := by funext y; exact Subsingleton.elim (α := Fin 1) _ _
      exact he ▸ hp
    exact Set.subset_iUnion _ e
  refine ⟨{e},singleton_nonempty _,by simp,fun u hu => ?_⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨e,mem_singleton_self _,?_⟩
  change Metric.infDist u (closedAttainable (answers Y 0) e) ≤ _
  rw [← hL]
  exact le_csSup ((rows_compact f).image (continuous_infDist_globalClosure _)).bddAbove
    ⟨u,hu,rfl⟩

theorem book_gamma (f : X → Y → Bool) (b : ℕ) :
    Gamma (answers Y b) (rows f) = if b = 0 ∨ Reply f 0 b then 0 else 1/2 := by
  change W (answers Y b) (rows f) 1 - W_inf (answers Y b) (rows f) = _
  by_cases hz : b = 0
  · subst b
    rw [book_no_bits,sub_self,ite_eq_left (Or.inl rfl)]
  have he := book f 0 b
  rw [pow_zero] at he
  rw [he,book_inf f (by omega : 1 ≤ b),sub_zero]
  simp [hz]

theorem book_gap (h : ¬ Reply f a b) :
    W (answers Y b) (rows f) (2^a) = 1/2 ∧
    W (answers Y b) (rows f) 1 = 1/2 ∧
    Gamma (answers Y b) (rows f) = (if b = 0 then 0 else 1/2) := by
  have h₀ : ¬ Reply f 0 b := fun ht => h (ht.mono (Nat.zero_le _) le_rfl)
  have he := book f 0 b
  rw [pow_zero,ite_eq_right h₀] at he
  exact ⟨(book f a b).trans (ite_eq_right h),he,by rw [book_gamma]; simp [h₀]⟩

end LogRank.Mail
