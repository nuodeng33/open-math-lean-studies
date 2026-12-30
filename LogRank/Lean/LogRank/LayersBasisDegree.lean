module

public import LogRank.LayersBasisTwist

/-! The filtered spaces of normalized, square-free monomials are
the exact spaces of products of genuine sign columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset

variable {X Y : Type} {n : ℕ} {f : X → Y → Bool} {c : Fin (n+1) → Y}

theorem sign_list (f : X → Y → Bool) (c : Fin (n+1) → Y) (j : Fin (n+1)) :
    ((Paths.signed f).col ∘ c) j * ((Paths.signed f).col ∘ c) j = 1 := by
  ext x
  exact (sq (Paths.signed f x (c j))).symm.trans (Angle.sign_square f x (c j))

private theorem product_mem (f : X → Y → Bool) (c : Fin (n+1) → Y)
    (d : ℕ) (S : Finset (Fin n)) (hs : S.card ≤ d) :
    layer ((Paths.signed f).col ∘ c) d S ∈ Halo.degree f d := by
  induction d generalizing S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    rw [h,layer_zero]
    exact Halo.degree_zero f
  | succ d ih =>
    rcases le_or_gt S.card d with h|h
    · rw [← layer_step,mul_comm]
      exact Halo.degree_step (ih S h) (c 0)
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    have hk : (S.erase j).card ≤ d := by
      have ht := card_erase_add_one hj
      omega
    rw [← insert_erase hj,← layer_insert (sign_list f c) (notMem_erase j S),mul_comm]
    exact Halo.degree_step (ih (S.erase j) hk) (c j.succ)

private theorem contains
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col)) (d : ℕ) :
    Halo.degree f d ≤ generated (layer ((Paths.signed f).col ∘ c) d) d := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨∅,mem_cut.mpr (by simp)⟩,?_⟩
    change layer _ 0 ∅ = _
    rw [layer_zero]
    ext x
    simp
  | succ d ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    let u : X → ℝ := fun x => ∏ j : Fin d, Paths.signed f x (w j.succ)
    have hu : u ∈ Halo.degree f d := Submodule.subset_span ⟨fun j => w j.succ,rfl⟩
    have hw : (Paths.signed f).col (w 0) ∈
        Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) := by
      rw [hc]
      exact Submodule.subset_span (Set.mem_range_self _)
    have he : (fun x => ∏ j, Paths.signed f x (w j)) = u * (Paths.signed f).col (w 0) := by
      ext x
      rw [Fin.prod_univ_succ,Pi.mul_apply,mul_comm]
      rfl
    change (fun x => ∏ j, Paths.signed f x (w j)) ∈ _
    rw [he]
    apply Halo.mul_span hw
    intro i
    rw [mul_comm]
    apply Halo.mul_span (ih hu)
    intro S
    exact layer_mem (sign_list f c) i (mem_cut.mp S.property)

theorem degree_eq
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col)) (d : ℕ) :
    Halo.degree f d = generated (layer ((Paths.signed f).col ∘ c) d) d := by
  apply le_antisymm (contains hc d)
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  exact product_mem f c _ _ (mem_cut.mp S.property)

end LogRank.Layers
