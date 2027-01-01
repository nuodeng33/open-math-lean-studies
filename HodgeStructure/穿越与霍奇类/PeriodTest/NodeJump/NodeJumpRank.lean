import NodeJumpTriple
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rank growth and the finite-quotient argument on the elliptic base. -/

namespace NodeJump
variable {M G : Type*} [AddCommGroup G]

structure Profile (M G : Type*) [AddCommGroup G] where
  mul : M → M → M
  dual : M → M
  rank : M → ℕ
  dim : M → ℕ
  jumps : M → G → ℕ
  rmul : ∀ p q, rank (mul p q) = rank p * dim q + dim p * rank q
  dmul : ∀ p q, dim (mul p q) = dim p * dim q
  rdual : ∀ p, rank (dual p) = rank p
  ddual : ∀ p, dim (dual p) = dim p
  tensor : ∀ {p q a b}, 0 < jumps p a → 0 < jumps q b →
    0 < jumps (mul p q) (a+b)

variable (P : Profile M G)

/-- The exponent of this nonempty convolution word is one more than the index. -/
def iter (p : M) : ℕ → M
  | 0 => p
  | n+1 => P.mul (iter p n) p

theorem iter_dim (p : M) (n : ℕ) :
    P.dim (iter P p n) = P.dim p ^ (n+1) := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter,P.dmul,ih,pow_succ _ (n+1)]

theorem iter_rank (p : M) (n : ℕ) :
    P.rank (iter P p n) = (n+1) * P.rank p * P.dim p ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, P.rmul, ih,iter_dim,pow_succ]
    ring

theorem iter_jump (p : M) {x : G} (hx : 0 < P.jumps p x) (n : ℕ) :
    0 < P.jumps (iter P p n) ((n+1) • x) := by
  induction n with
  | zero => simpa [iter, one_nsmul] using hx
  | succ n ih =>
    rw [iter,succ_nsmul]
    exact P.tensor ih hx

/-- Bounds supplied by a finite table of simple constituents. -/
def FiniteList (p : M) : Prop :=
  ∃ (C : ℕ) (S : Finset G), ∀ n,
    P.rank (iter P p n) ≤ C * P.dim (iter P p n) ∧
    ∀ x, 0 < P.jumps (iter P p n) x → x ∈ S

theorem rank_zero (p : M) (h : FiniteList P p) (hd : 0 < P.dim p) :
    P.rank p = 0 := by
  obtain ⟨C,S,hb⟩ := h
  have hineq := (hb (C * P.dim p)).1
  rw [iter_rank,iter_dim,pow_succ, mul_comm (P.dim p ^ (C * P.dim p)) (P.dim p), ← mul_assoc] at hineq
  have hh := Nat.le_of_mul_le_mul_right hineq (pow_pos hd _)
  by_contra hne
  have hh' := Nat.le_mul_of_pos_right (C * P.dim p+1) (Nat.pos_of_ne_zero hne)
  omega

theorem rank_dual (p : M) :
    P.rank (P.mul p (P.dual p)) = 2 * P.rank p * P.dim p := by
  rw [P.rmul, P.rdual, P.ddual]
  ring

theorem separate (v w : M) (hv : P.rank v = 4) (hw : P.rank w = 5)
    (dv : P.dim v = 90) (dw : P.dim w = 90) :
    P.mul v (P.dual v) ≠ P.mul w (P.dual w) := by
  intro h
  have hr := congrArg P.rank h
  rw [rank_dual,rank_dual,hv,hw,dv,dw] at hr
  omega

theorem jump_zero {A : Type*} {b : (Slot A → ℤ) →+ G} (hb : Complete b)
    (p : M) (h : FiniteList P p) (x : Slot A → ℤ) (hx : 0 < P.jumps p (b x)) :
    b x = 0 := by
  obtain ⟨C,S,hb'⟩ := h
  have hc : S.card < (Finset.range (S.card+1)).card := by simp
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun n : ℕ => (n+1) • b x) (fun n _ => (hb' n).2 _ (iter_jump P p hx n))
  have aux (a c : ℕ) (ha : a < c) (h' : (a+1) • b x = (c+1) • b x) : b x = 0 := by
    apply torsionFree hb x (c-a) (by omega)
    apply add_left_cancel (a := (a+1) • b x)
    rw [← add_nsmul, show a + 1 + (c-a) = c+1 by omega, add_zero, h']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt he
  · exact aux j i hgt he.symm

end NodeJump
