module

public import TR03.Contract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! One and two principal extensions by coordinates outside the pivot set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset

variable {ι : Type*} [DecidableEq ι] {P : Sq ι} {C : Finset ι}

def minor (P : Sq ι) (C : Finset ι) := (principal P C).det

theorem extend_minor {β : Type*} [Fintype β] [DecidableEq β] (hc : minor P C ≠ 0)
    (f : β → ι) (hf : Function.Injective f) (hC : ∀ i, f i ∉ C) (I : Finset ι)
    (hs : ∀ i, i ∈ I ↔ i ∈ C ∨ ∃ j, f j = i) :
    minor P I = minor P C * ((residual P C).submatrix f f).det := by
  let e : (↥C ⊕ β) → ι := Sum.elim Subtype.val f
  have h₁ : Function.Injective e :=
    Subtype.val_injective.sumElim hf fun a b h => hC b (h ▸ a.property)
  have h₂ (u : ↥C ⊕ β) : e u ∈ I := by
    rw [hs]
    cases u with
    | inl i => exact Or.inl i.property
    | inr j => exact Or.inr ⟨j,rfl⟩
  let g (u : ↥C ⊕ β) : I := ⟨e u,h₂ u⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => h₁ (congrArg (fun i : I => i.val) h),fun i => ?_⟩
    rcases (hs i.val).mp i.property with hi | ⟨j,hj⟩
    · exact ⟨Sum.inl ⟨i.val,hi⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr j,Subtype.ext hj⟩
  let d := Equiv.ofBijective g hg
  have hb : (principal P I).submatrix d d = fromBlocks (principal P C)
      (P.submatrix Subtype.val f) (P.submatrix f Subtype.val) (P.submatrix f f) := by
    ext (i | i) (j | j) <;> rfl
  let _ := invertibleOfIsUnitDet (principal P C) (isUnit_iff_ne_zero.mpr hc)
  rw [minor,← det_submatrix_equiv_self d,hb,det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  congr 2

variable [Fintype ι]

theorem minor_one (hc : minor P C ≠ 0) (i : ↥(Cᶜ : Finset ι)) :
    minor P (insert i.val C) = minor P C * contract P C i i := by
  have he := extend_minor hc (fun _ : Unit => i.val) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => mem_compl.mp i.property) (insert i.val C) (by
      intro j; simp only [mem_insert]; simp [or_comm,eq_comm])
  rw [he,Matrix.det_unique]
  rfl

theorem minor_two (hc : minor P C ≠ 0) (i j : ↥(Cᶜ : Finset ι)) (hne : i ≠ j) :
    minor P (insert j.val (insert i.val C)) =
      minor P C * Projection.pairArea (contract P C) i j := by
  let f (a : Fin 2) := if a = 0 then i.val else j.val
  have h : i.val ≠ j.val := fun he => hne (Subtype.ext he)
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f,h,Ne.symm h]
  have hC : ∀ a, f a ∉ C := by
    intro a
    dsimp [f]
    split
    · exact mem_compl.mp i.property
    · exact mem_compl.mp j.property
  have hs (u : ι) : u ∈ insert j.val (insert i.val C) ↔ u ∈ C ∨ ∃ z, f z = u := by
    simp only [mem_insert]
    constructor
    · rintro (rfl|rfl|hu)
      · exact Or.inr ⟨1,rfl⟩
      · exact Or.inr ⟨0,rfl⟩
      · exact Or.inl hu
    rintro (hu|⟨z,rfl⟩)
    · exact Or.inr (Or.inr hu)
    dsimp [f]
    split <;> simp
  rw [extend_minor hc f hf hC _ hs,det_fin_two]
  rfl

end TR03
