module

public import LogRank.PairedPowers

/-! A dimension argument for Hilbert growth. Filter a product by
the number of factors from a codimension-one subspace. The old and
new quotient spaces need only be compatible for this one step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Submodule

variable {X : Type} [Fintype X]
    {D E U V L A B : Space X}

theorem inc_add (D : Space X) (hab : B ≤ A) :
    inc (D ⊔ B) A + inc D B = inc D A := by
  have h := ProductGrowth.mono (le_sup_left : D ≤ D ⊔ B)
  have h' := ProductGrowth.mono (sup_le_sup (le_refl D) hab)
  unfold inc
  rw [sup_assoc,sup_eq_right.mpr hab]
  omega

theorem transfer_inc (hl : dim L ≤ 1) (h : L * D ≤ E) :
    inc E (L * A) ≤ inc D A := by
  obtain ⟨C,hc,hd⟩ := difference (le_sup_left : D ≤ D ⊔ A)
  have hx : E ⊔ L * A ≤ E ⊔ L * C := by
    apply sup_le le_sup_left
    apply (prod_le le_rfl (le_sup_right.trans hc.ge)).trans
    rw [Submodule.mul_sup]
    exact sup_le_sup h le_rfl
  have hh := (ProductGrowth.mono hx).trans (dim_sup _ _)
  have he : dim (L*C) ≤ dim C := (dim_mul _ _).trans
    ((Nat.mul_le_mul_right _ hl).trans_eq (one_mul _))
  unfold inc
  omega

def face (U V : Space X) (i m : ℕ) (S : Space X) := U^i * (V^m*S)

def nextFace (U V : Space X) (i : ℕ) (S : Space X) : ℕ → Space X
  | 0 => ⊥
  | m+1 => face U V (i+1) m S

omit [Fintype X] in
theorem face_mul (U V : Space X) (i m : ℕ) (S : Space X) :
    U * face U V i m S = face U V (i+1) m S := by
  rw [face,face,← mul_assoc,← pow_succ']

omit [Fintype X] in
theorem face_step (U V : Space X) (i m : ℕ) (S : Space X) :
    V * face U V i m S = face U V i (m+1) S := by
  rw [face,face,mul_left_comm,← mul_assoc V,← pow_succ']

omit [Fintype X] in
theorem face_le (hu : U ≤ V) (i m : ℕ) (S : Space X) :
    nextFace U V i S m ≤ face U V i m S := by
  cases m with
  | zero => exact bot_le
  | succ m =>
    rw [nextFace,← face_mul,← face_step]
    exact prod_le hu le_rfl

omit [Fintype X] in
theorem into_face (hl : L ≤ V) (i m : ℕ) (S : Space X) :
    L * nextFace U V i S m ≤ face U V (i+1) m S := by
  cases m with
  | zero => rw [nextFace,mul_bot]; exact bot_le
  | succ m =>
    rw [nextFace,← face_step]
    exact prod_le hl le_rfl

theorem slice_bound (hv : V = U ⊔ L) (hl : dim L ≤ 1)
    (hd : V*D ≤ E) (i m : ℕ) (S : Space X) :
    inc E (face U V i (m+1) S) + inc D (nextFace U V i S m) ≤
      inc E (face U V (i+1) m S) + inc D (face U V i m S) := by
  have h₁ : U ≤ V := le_sup_left.trans hv.ge
  have h₂ : L ≤ V := le_sup_right.trans hv.ge
  have hx : L*(D ⊔ nextFace U V i S m) ≤ E ⊔ face U V (i+1) m S := by
    rw [Submodule.mul_sup]
    exact sup_le_sup ((prod_le h₂ le_rfl).trans hd) (into_face h₂ _ _ _)
  have he := transfer_inc (A := face U V i m S) hl hx
  have hz : face U V i (m+1) S = face U V (i+1) m S ⊔ L*face U V i m S := by
    rw [← face_step,← face_mul]
    exact (congrArg (· * face U V i m S) hv).trans (Submodule.sup_mul _ _ _)
  rw [hz]
  have hh := inc_add D (face_le h₁ i m S)
  have hm := ProductGrowth.mono (le_sup_left : E ≤ E ⊔ face U V (i+1) m S)
  unfold inc at *
  rw [← sup_assoc E]
  omega

end LogRank.Paired
