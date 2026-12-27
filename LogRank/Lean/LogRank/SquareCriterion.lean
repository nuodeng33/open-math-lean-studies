module

public import LogRank.SampleHost

/-! One finite obstruction to the real log-rank conjecture.
Both sides of the local square have exactly the size of the host rank
cap. The law defining success does not require a preselected basis or
a fixed set of allowed correction values.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open Sample
variable {r N H A b p j : ℕ}

/-- At the test size and every larger size. -/
def PolySquare (b j : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, 2 ≤ r → ∀ N : ℕ, 2^(A*height r^p) ≤ N →
    SquareRule r N (r*(b*height r^j))

/-- A single host size at each rank suffices. -/
def FixedSquare (b j : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, 2 ≤ r →
    SquareRule r (2^(A*height r^p)) (r*(b*height r^j))

theorem PolySquare.fixed (h : PolySquare b j) : FixedSquare b j := by
  obtain ⟨A,p,h⟩ := h
  exact ⟨A,p,fun r hr => h r hr _ le_rfl⟩

theorem Claim.squares (h : Claim) (b j : ℕ) : PolySquare b j := by
  obtain ⟨A,p,h⟩ := claim_iff_covers.mp h
  refine ⟨A+2,p+1,fun r hr N hN g hg => ?_⟩
  have hh := height_pos r
  have h₁ : A*height (bitMatrix g).rank^p ≤ A*height r^(p+1) :=
    Nat.mul_le_mul_left A ((Nat.pow_le_pow_left (height_mono hg) p).trans
      (Nat.pow_le_pow_right hh (Nat.le_succ p)))
  have h₂ : height r ≤ height r^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos hh _)
  refine square_of_covers (by omega) ?_ (Nat.two_pow_pos _) (h _ _ g false) (h _ _ g true)
  rw [← mul_two,← pow_succ]
  apply le_trans _ hN
  apply le_trans (Nat.mul_le_mul_left _ (lt_two_height r).le)
  rw [← pow_add,add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fixed_height_bound (hH : 1 ≤ H) :
    let u := (A+b+1)*H^(p+j+1)
    0 < u ∧ H ≤ u ∧ A*H^p ≤ u ∧ b*H^j ≤ u := by
  dsimp only
  have h₁ : H ≤ H^(p+j+1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos hH _)
  refine ⟨Nat.mul_pos (by omega) (pow_pos hH _),
    h₁.trans (Nat.le_mul_of_pos_left _ (by omega)),?_,?_⟩
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hH (by omega))
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hH (by omega))

theorem FixedSquare.claim (h : FixedSquare b j) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply (claim_iff_stable 0).mpr
  refine ⟨524288*(A+b+1)^2,(p+j+1)*2,fun R X Y _ _ f hf hs => ?_⟩
  by_contra! hr
  let r := (bitMatrix f).rank
  let H := (A+b+1)*height r^(p+j+1)
  obtain ⟨hh,hi,hN,hB⟩ := fixed_height_bound (A := A) (p := p) (b := b) (j := j)
    (show 1 ≤ height r from height_pos r)
  have hb : barrier H ≤ 524288*(A+b+1)^2 * height R^((p+j+1)*2) := by
    unfold barrier H
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) _)
  have he : r+1 ≤ 2^H := (lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) hi)
  obtain ⟨g,hg,he'⟩ := rigid_of_stable hs (show (bitMatrix f).rank = r from rfl) hr hh he
    (Nat.pow_le_pow_right (by decide) hN) hB hb
  exact (rigid_iff g).mp he' (h r hr g hg)

theorem claim_iff_fixed_square (b j : ℕ) : Claim ↔ FixedSquare b j :=
  ⟨fun h => (h.squares b j).fixed,FixedSquare.claim⟩

theorem claim_iff_square (b j : ℕ) : Claim ↔ PolySquare b j :=
  ⟨fun h => h.squares b j,fun h => h.fixed.claim⟩

end LogRank
