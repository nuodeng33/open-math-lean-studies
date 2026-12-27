module

public import LogRank.SparseDirection
public import LogRank.StableCriterion

/-! Rank rigidity on stable tables. A prescribed fractional
decrease costs a definite power of two in relative area. Applying
this to the sparse edit extraction excludes such approximations on
every large rectangle of a sufficiently stable table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sparse

variable {s r g a b d n : ℕ}

/-- An integer version of the elementary binomial lower bound. -/
theorem binomial_gain (s t n : ℕ) :
    (s+n*t)*s^n ≤ s*(s+t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (s+(n+1)*t)*s^(n+1) + n*t*t*s^n := Nat.le_add_right _ _
      _ = (s+n*t)*s^n*(s+t) := by ring
      _ ≤ s*(s+t)^n*(s+t) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ (s+t),Nat.mul_assoc]

theorem double_le_pow (hs : 0 < s) (hg : 0 < g) (h : g*s+r ≤ g*r) :
    2*s^g ≤ r^g := by
  have hsr : s ≤ r := Nat.le_of_mul_le_mul_left (by omega) hg
  have hgain : 2*s ≤ s+g*(r-s) := by rw [Nat.mul_sub]; omega
  have he := binomial_gain s (r-s) g
  rw [Nat.add_sub_of_le hsr] at he
  apply Nat.le_of_mul_le_mul_left _ hs
  rw [← Nat.mul_assoc,Nat.mul_comm s 2]
  exact (Nat.mul_le_mul_right _ hgain).trans he

/-- Losing a factor 2^n in area cannot compensate for the rank
drop once the exponent is at least g(n+1). -/
theorem power_loss (hs : 0 < s) (hg : 0 < g) (h : g*s+r ≤ g*r)
    (ha : g*(n+1) ≤ a) : 2^n*s^a < r^a := by
  have hsr : s ≤ r := Nat.le_of_mul_le_mul_left (by omega) hg
  have hp := Nat.pow_le_pow_left (double_le_pow hs hg h) (n+1)
  rw [mul_pow,← pow_mul,← pow_mul] at hp
  calc
    _ < 2^(n+1)*s^a :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
        (pow_pos hs a)
    _ = (2^(n+1)*s^(g*(n+1))) * s^(a-g*(n+1)) := by
      rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le ha]
    _ ≤ r^(g*(n+1)) * r^(a-g*(n+1)) :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_left hsr _)
    _ = r^a := by rw [← pow_add,Nat.add_sub_of_le ha]

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}

/-- Usable for any of the feature degrees in the stable table model. -/
theorem stable_rank_barrier (h : Stable f d a) (A : Finset X) (B : Finset Y)
    (hs : 0 < s) (hg : 0 < g) (hr : g*s+(bitMatrix f).rank ≤ g*(bitMatrix f).rank)
    (ha : g*(n+1) ≤ a) (harea : Fintype.card X * Fintype.card Y ≤ 2^n * (A.card*B.card)) :
    s < (bitMatrix (block f A B)).rank := by
  let _ := h.left
  let _ := h.right
  have hpos : 0 < A.card*B.card := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le harea)
  apply h.rank_gt A B hs
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ harea)
  rw [Nat.mul_comm (2^n),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (power_loss hs hg hr ha) hpos

/-- A rectangle with an exact sparse-edit witness. The values of
changed entries are arbitrary reals. -/
def Witness (f : X → Y → Bool) (a b g : ℕ) : Prop :=
  let r := (bitMatrix f).rank
  ∃ (S : Finset X) (T : Finset Y), Fintype.card X ≤ 2^a*S.card ∧
    Fintype.card Y ≤ 2^a*T.card ∧ ∃ L : Matrix ↥S ↥T ℝ, g*L.rank+r ≤ g*r ∧
      r * nnz (bitMatrix (block f S T) - L) ≤ b * (S.card*T.card)

theorem Witness.rank_block (w : Witness f a b g) (hg : 0 < g)
    (hr : 0 < (bitMatrix f).rank) (hb : 32*g*b ≤ (bitMatrix f).rank) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X * Fintype.card Y ≤ 2^(2*a+64*g*b+2) * (U.card*V.card) ∧
      (bitMatrix (block f U V)).rank ≤ retain (2*g) (bitMatrix f).rank := by
  obtain ⟨S,T,hS,hT,L,hL,hs⟩ := w
  obtain ⟨U,_,V,_,hU,hV,he⟩ := edit_inside (bitMatrix f) S T L hr hg hb
    (Matrix.rank_submatrix_le _ _ _) hL hs
  refine ⟨U,V,?_,he⟩
  apply le_trans (Nat.mul_le_mul (hS.trans (Nat.mul_le_mul_left _ hU))
    (hT.trans (Nat.mul_le_mul_left _ hV)))
  rw [show 2*a+64*g*b+2 = (a+1)+(a+(64*g*b+1)) by omega,
    pow_add 2 (a+1) (a+(64*g*b+1)),pow_add 2 a 1,
    pow_add 2 a (64*g*b+1),pow_one]
  exact Nat.le_of_eq (by ac_rfl)

theorem stable_no_witness (h : Stable f d n) (hg : 0 < g)
    (hr : 2 ≤ (bitMatrix f).rank) (hb : 32*g*b ≤ (bitMatrix f).rank)
    (hn : 2*g*(2*a+64*g*b+3) ≤ n) : ¬ Witness f a b g := by
  intro w
  obtain ⟨U,V,ha,he⟩ := w.rank_block hg (by omega) hb
  have hs : 0 < retain (2*g) (bitMatrix f).rank :=
    (show 0 < (bitMatrix f).rank / 2 by omega).trans_le (half_le_retain hg)
  have h2 := Nat.mul_pos (by decide : 0 < 2) hg
  exact he.not_gt (stable_rank_barrier h U V hs h2 ((le_retain h2).mp le_rfl) hn ha)

/-- Small original rank can be excluded using the ordinary row
protocol and the stable one-patch inequality. -/
theorem low_rank (h : Stable f 0 n) (hn : (bitMatrix f).rank+2 < n) :
    (bitMatrix f).rank ≤ 1 := by
  let _ := h.left
  let _ := h.right
  have hp := computes_rank_succ f
  apply h.rank_le_one_of_patch (by omega) _ (patch_of_covers (hp.covers false) (hp.covers true) 0)
  rw [← mul_two,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end LogRank.Sparse
