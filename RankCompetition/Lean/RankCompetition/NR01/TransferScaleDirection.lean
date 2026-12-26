module

public import RankCompetition.NR01.TransferScaleNormalize

/-! A single resolved live row determines the right-hand
profile up to scale. A single resolved live column does the
same for the left-hand profile. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n : ℕ} {a : Term n}

def RowFixed (a : Term n) :=
  ∃ i, a.u i ≠ 0 ∧ ∀ j, RationalAt n (a.val i j)

def Oriented (a : Term n) := Regular 1 a ∨ RowFixed a ∨ RowFixed a.flip

def Follows (a b : Term n) :=
  (∀ i j, b.val i j = a.val i j) ∧ (∀ i, b.u i = 0 ↔ a.u i = 0) ∧
    ∀ j, b.v j = 0 ↔ a.v j = 0

lemma RowFixed.factor (h : RowFixed a) :
    ∃ b, Follows a b ∧ Over n b.v := by
  obtain ⟨i,hi,hh⟩ := h
  let b : Term n := ⟨fun x => a.u x / a.u i,fun y => a.u i*a.v y,
    fun x => div_nonneg (a.un _) (a.un _),fun y => mul_nonneg (a.un _) (a.vn _)⟩
  refine ⟨b,⟨fun x y => ?_,fun _ => by simp [b,hi],fun _ => by simp [b,hi]⟩,hh⟩
  simp only [b,Term.val]
  field_simp

lemma Oriented.factor (h : Oriented a) (hn : 0 < n) :
    ∃ b, Follows a b ∧ (Over n b.u ∨ Over n b.v) := by
  rcases h with h|h|h
  · obtain ⟨b,hb,_,he,hu,hv⟩ := realize hn h
    exact ⟨b,⟨he,hu,hv⟩,Or.inl hb⟩
  · obtain ⟨b,hb,ht⟩ := h.factor
    exact ⟨b,hb,Or.inr ht⟩
  obtain ⟨b,hb,ht⟩ := h.factor
  refine ⟨b.flip,⟨fun i j => ?_,hb.2.2,hb.2.1⟩,Or.inl ht⟩
  have hh := hb.1 j i
  simp only [Term.val,Term.flip] at hh ⊢
  rwa [mul_comm (b.v i),mul_comm (a.u i)]

end RankCompetition.NR01.Transfer.Scale
