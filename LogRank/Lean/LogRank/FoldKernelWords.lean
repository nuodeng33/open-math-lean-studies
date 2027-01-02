module

public import LogRank.FoldWord
public import LogRank.FoldKernelMass

/-! The word Hankel matrix commutes with renaming letters and extension by zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Square
open scoped Classical

variable {Z V : Type} {d : ℕ}

private theorem range_of_append (e : Z ↪ V) {a b : Key V d}
    {w : Key Z d} (hw : w.val.map e = a.val ++ b.val) :
    a ∈ Set.range (along d e) ∧ b ∈ Set.range (along d e) := by
  have hu : (w.val.take a.val.length).map e = a.val := by
    rw [List.map_take,hw,List.take_left]
  have hv : (w.val.drop a.val.length).map e = b.val := by
    rw [List.map_drop,hw,List.drop_left]
  have ha := congrArg List.length hu
  have hb := congrArg List.length hv
  rw [List.length_map] at ha hb
  exact ⟨⟨⟨_,ha.trans_le a.property⟩,Subtype.ext hu⟩,
    ⟨⟨_,hb.trans_le b.property⟩,Subtype.ext hv⟩⟩

variable [Fintype Z] [Fintype V]

theorem hankel_along (e : Z ↪ V) (v : Key V d → ℝ) (a b : Key Z d) :
    hankel v (along d e a) (along d e b) = hankel ((inject d e)ᵀ *ᵥ v) a b := by
  have he : along d e a = empty V d ↔ a = empty Z d :=
    ⟨fun h => (along d e).injective (h.trans (along_empty d e).symm),
      fun h => (congrArg (along d e) h).trans (along_empty d e)⟩
  simp only [hankel,of_apply,he]
  split
  · rfl
  rcases le_or_gt (a.val.length+b.val.length) d with h|h
  · have h' : (along d e a).val.length + (along d e b).val.length ≤ d := by
      rwa [along_length,along_length]
    refine (merge_read _ _ h' _).trans (Eq.trans ?_ (merge_read a b h _).symm)
    rw [inject_pull]
    apply congrArg v
    apply Subtype.ext
    exact (List.map_append (f := e) (l₁ := a.val) (l₂ := b.val)).symm
  have h' : d < (along d e a).val.length + (along d e b).val.length := by
    rwa [along_length,along_length]
  rw [merge_zero_long _ _ h',merge_zero_long _ _ h]

theorem hankel_pull (e : Z ↪ V) (v : Key V d → ℝ) :
    hankel ((inject d e)ᵀ *ᵥ v) = (inject d e)ᵀ * hankel v * inject d e := by
  ext a b
  rw [← hankel_along]
  simp [Matrix.mul_apply,inject,ite_mul,mul_ite]

theorem hankel_inject (e : Z ↪ V) (v : Key Z d → ℝ) :
    hankel (inject d e *ᵥ v) = inject d e * hankel v * (inject d e)ᵀ := by
  ext a b
  by_cases h : a ∈ Set.range (along d e) ∧ b ∈ Set.range (along d e)
  · rcases h with ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    rw [hankel_along,inject_left]
    simp [Matrix.mul_apply,inject,ite_mul,mul_ite]
  have he : (inject d e * hankel v * (inject d e)ᵀ) a b = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun y _ => ?_
    rw [Matrix.mul_apply,sum_mul]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : a = along d e x
    · have hy : b ≠ along d e y := fun hy => h ⟨⟨x,hx.symm⟩,⟨y,hy.symm⟩⟩
      simp [inject,hy]
    simp [inject,hx]
  rw [he,hankel,of_apply]
  split
  · rfl
  rcases le_or_gt (a.val.length+b.val.length) d with ht|ht
  · refine (merge_read a b ht _).trans (inject_zero _ _ _ ?_)
    rintro ⟨w,hw⟩
    exact h (range_of_append e (w := w) (congrArg Subtype.val hw))
  exact merge_zero_long _ _ ht _

end LogRank.Fold
