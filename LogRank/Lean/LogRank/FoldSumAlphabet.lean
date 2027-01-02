module

public import LogRank.FoldWord

/-! Keep the first alphabet and add only the second alphabet's unused letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

namespace Amalgam

variable {Z V I D : Type}

abbrev Extra (f : Z ↪ I) := {a : I // a ∉ Set.range f}

def layout (f : Z ↪ I) : Z ⊕ Extra f ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl (Extra f))).trans
    (Equiv.sumCompl (fun a => a ∈ Set.range f))

def place (e : Z ↪ V) (f : Z ↪ I) : Z ⊕ Extra f ↪ V ⊕ Extra f where
  toFun := Sum.map e id
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)

def left (V : Type) (f : Z ↪ I) : V ↪ V ⊕ Extra f := ⟨Sum.inl,Sum.inl_injective⟩

def right (e : Z ↪ V) (f : Z ↪ I) : I ↪ V ⊕ Extra f :=
  (layout f).symm.toEmbedding.trans (place e f)

def combine (f : Z ↪ I) (u : V → D) (v : I → D) : V ⊕ Extra f → D :=
  Sum.elim u fun a => v a.val

theorem placed (e : Z ↪ V) (f : Z ↪ I) (a : Z ⊕ Extra f) :
    right e f (layout f a) = place e f a := by
  change place e f ((layout f).symm (layout f a)) = _
  rw [Equiv.symm_apply_apply]

theorem shared (e : Z ↪ V) (f : Z ↪ I) :
    e.trans (left V f) = f.trans (right e f) := by
  ext a
  exact (placed e f (.inl a)).symm

theorem overlap (e : Z ↪ V) (f : Z ↪ I) {a : I} {b : V}
    (h : right e f a = left V f b) : a ∈ Set.range f := by
  obtain ⟨c,rfl⟩ := (layout f).surjective a
  rw [placed] at h
  cases c with
  | inl i => exact ⟨i,rfl⟩
  | inr i => cases h

theorem combine_right {e : Z ↪ V} {f : Z ↪ I} {u : V → D} {v : I → D}
    (h : ∀ a, u (e a) = v (f a)) (b : I) :
    combine f u v (right e f b) = v b := by
  obtain ⟨a,rfl⟩ := (layout f).surjective b
  rw [placed]
  cases a with
  | inl i => exact h i
  | inr i => rfl

theorem sum_split [Fintype Z] [Fintype I] (f : Z ↪ I) (v : I → ℝ) :
    (∑ a, v (f a)) + (∑ a : Extra f, v a.val) = ∑ a, v a := by
  have hh := Fintype.sum_equiv (layout f) (fun i => v (layout f i)) v (fun _ => rfl)
  rw [Fintype.sum_sum_type] at hh
  exact hh

theorem sum_combine [Fintype Z] [Fintype I] [Fintype V] (f : Z ↪ I)
    (u : V → ℝ) (v : I → ℝ) :
    (∑ a, combine f u v a) + (∑ a, v (f a)) = (∑ a, u a) + ∑ a, v a := by
  rw [Fintype.sum_sum_type,add_assoc,add_comm _ (∑ a, v (f a))]
  exact congrArg ((∑ a, u a) + ·) (sum_split f v)

end Amalgam

end LogRank.Fold
