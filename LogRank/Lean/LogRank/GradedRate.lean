module

public import LogRank.HilbertSlice

/-!
A normalized growth bound for arbitrary seeds, including
compatible quotients. The proof lifts through a generating
line using only finite-dimensional dimension inequalities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Submodule Module
variable {X : Type} [Fintype X]
    {D E U V L : Space X}

def Rate (V : Space X) : Prop :=
  ∀ (D E : Space X), V * D ≤ E → ∀ (i : ℕ) (S : Space X),
    (i+1)*inc E (V^(i+1)*S) ≤ (dim V+i)*inc D (V^i*S)

theorem Rate.inside (h : Rate U) (hu : U ≤ V) (hd : V*D ≤ E)
    (i m : ℕ) (S : Space X) :
    (i+1)*inc E (face U V (i+1) (m+1) S) + (dim U+i)*inc D (face U V (i+1) m S) ≤
      (dim U+i)*inc D (face U V i (m+1) S) + (i+1)*inc E (face U V (i+1+1) m S) := by
  have hx : U*(D ⊔ face U V (i+1) m S) ≤ E ⊔ face U V (i+1+1) m S := by
    rw [Submodule.mul_sup,face_mul]
    exact sup_le_sup ((prod_le hu le_rfl).trans hd) le_rfl
  have hy := h _ _ hx i (V^(m+1)*S)
  have hl := inc_add D (face_le hu i (m+1) S)
  have hr := inc_add E (face_le hu (i+1) (m+1) S)
  rw [nextFace] at hl hr
  rw [← hl,← hr,Nat.mul_add,Nat.mul_add (dim U+i)]
  unfold face at *
  omega

private theorem combine {x y a b c k i m : ℕ}
    (h : (i+1)*x+(k+i)*b ≤ (k+i)*a+(i+1)*y)
    (g : x+c ≤ y+b)
    (e : (i+1+1+m)*y ≤ (k+(i+1))*b+(m+1)*c) :
    (i+1+(m+1))*x ≤ (k+i)*a+(m+1+1)*b := by
  nlinarith only [h,Nat.mul_le_mul_left (m+1) g,e]

theorem Rate.tail (h : Rate U) (hv : V = U ⊔ L) (hl : dim L ≤ 1)
    (hd : V*D ≤ E) (i m : ℕ) (S : Space X) :
    (i+1+m)*inc E (face U V (i+1) m S) ≤
      (dim U+i)*inc D (face U V i m S) + (m+1)*inc D (nextFace U V i S m) := by
  have hu : U ≤ V := le_sup_left.trans hv.ge
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero]
    exact (h _ _ ((prod_le hu le_rfl).trans hd) i (V^0*S)).trans (Nat.le_add_right _ _)
  | succ m ih =>
    rw [nextFace]
    exact combine (h.inside hu hd i m S) (slice_bound hv hl hd (i+1) m S) (ih (i+1))

theorem Rate.extend (h : Rate U) (hv : V = U ⊔ L) (hl : dim L ≤ 1)
    (hk : dim V = dim U + 1) : Rate V := by
  intro D E hd m S
  have hx := h.tail hv hl hd 0 m S
  have hy := slice_bound hv hl hd 0 m S
  have he (n : ℕ) : face U V 0 n S = V^n*S := by rw [face,pow_zero,one_mul]
  rw [he] at hx
  rw [he,he] at hy
  rw [hk]
  nlinarith only [hx,Nat.mul_le_mul_left (m+1) hy]

theorem rate (V : Space X) : Rate V := by
  induction V using WellFounded.induction
    (measure (fun W : Space X => dim W)).wf with
  | h V ih =>
    by_cases hz : dim V = 0
    · rw [show V = ⊥ from Submodule.finrank_eq_zero.mp hz]
      intro D E _ i S
      rw [pow_succ,Submodule.mul_bot,Submodule.bot_mul,inc,sup_bot_eq,
        Nat.sub_self,mul_zero]
      exact Nat.zero_le _
    obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < dim V by omega)
    have hn : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    have hu : line v.val ≤ V := (span_singleton_le_iff_mem _ _).mpr v.property
    obtain ⟨U,he,hd⟩ := difference hu
    have h₁ : dim (line v.val) = 1 := finrank_span_singleton hn
    rw [h₁] at hd
    have hi := ih U (show dim U < dim V by omega)
    exact hi.extend (by rw [sup_comm]; exact he.symm) h₁.le (by omega)

theorem consecutive (V S : Space X) (i : ℕ) :
    (i+1)*dim (V^(i+1)*S) ≤ (dim V+i)*dim (V^i*S) := by
  have h := rate V ⊥ ⊥ (by rw [Submodule.mul_bot]) i S
  simpa only [inc,bot_sup_eq,dim_bot,Nat.sub_zero] using h

end LogRank.Paired
