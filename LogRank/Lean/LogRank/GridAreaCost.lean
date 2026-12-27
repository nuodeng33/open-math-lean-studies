module

public import LogRank.GridInversion

/-! Only an area bound on a sparse rectangle is needed at the
original rank cap. The same bound is inherited by every subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open SignTest
variable {s d j : ℕ}

def AtCap (R d : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), (bitMatrix f).rank ≤ R → SignTest.Patch f R d

omit [Nonempty X] [Nonempty Y] in
theorem AtCap.direction (h : AtCap R d) (hs : 4 ≤ s) (hc : s ≤ R)
    (hf : (bitMatrix f).rank ≤ s) : Direction f ((s+1)/2) (2^(d+4)) := by
  apply or_iff_not_imp_left.mpr
  intro hx
  obtain ⟨A,hA⟩ := not_forall.mp hx
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro B
  by_cases hb : B.Nonempty
  · let _ := ha.to_subtype
    let _ := hb.to_subtype
    obtain ⟨U,V,b,hu,hv⟩ := h _ _ (block f A B)
      ((rank_pullInputs _ (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)).trans (hf.trans hc))
    exact (split_sides (d := d) hs hf A B ha hb
      ⟨U,V,b,hu,(Nat.mul_le_mul_right _ hc).trans hv⟩).resolve_left hA
  exact empty_side _ _ _ hb

theorem AtCap.levels (h : AtCap R d) (k : ℕ) :
    AllBelow (min R (2^k+1)) (k*(d+4+height R)+4) := by
  induction k with
  | zero =>
    intro X Y _ _ f hf
    apply (computes_rank_succ f).weaken
    simp at hf ⊢
    omega
  | succ k ih =>
    let s := min R (2^(k+1)+1)
    by_cases hs : 4 ≤ s
    case neg =>
      intro X Y _ _ f hf
      change (bitMatrix f).rank ≤ s at hf
      exact (computes_rank_succ _).weaken (by omega)
    have hsR : s ≤ R := min_le_left _ _
    have he : StripStep s (min R (2^k+1)) (2^(d+4)) := by
      intro X Y _ _ f hf
      apply (h.direction hs hsR hf).mono _ le_rfl
      unfold s
      rw [pow_succ]
      omega
    have ht : 2^(d+4)*(s+1) ≤ 2^(d+4+height R) := by
      rw [pow_add (2:ℕ) (d+4)]
      exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hsR).trans (lt_two_height R))
    rw [Nat.succ_mul, Nat.add_comm (k*_), Nat.add_assoc]
    exact he.compute (Nat.two_pow_pos _) ht ih

def depth (R d : ℕ) := height R*(d+4+height R)+4

theorem AtCap.protocol (e : AtCap R d) : AllBelow R (depth R d) := by
  have he := e.levels (height R)
  rw [min_eq_left ((lt_two_height R).le.trans (Nat.le_succ _))] at he
  exact he

theorem SquareAt.direct_protocol (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (ht : R ≤ 2*D) : AllBelow R (depth R (16*n)) :=
  AtCap.protocol fun _ _ _ _ _ _ _ hf => e.direct hd hn hf ht

theorem SquareAt.protocol (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (hj : R+1 ≤ D*4^j) : AllBelow R (depth R (16*n + SparsePhase.areaCost j)) :=
  AtCap.protocol fun _ _ _ _ _ _ _ hf => e.patch hd hn hf hj

end LogRank.Grid
