module

public import LogRank.LookupPolicy

/-! Two simultaneous invariant potentials on the very same
table and with the same range bound. Only one gives a cheap
packing. The raw one is the actual polynomial-curve construction
with the coordinate basis, not a separate additive penalty. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

theorem local_ready (r : ℕ) : Ready lookup (localValue r) (64*scale r) := by
  have hh := (local_agree r).ready (chosen_ready r)
  refine ⟨⟨fun p q hp hq => ?_,hh.all.pay⟩,hh.test⟩
  have ht := hh.all.bound _ _ hp hq
  have he : 1 ≤ (height r:ℝ) := by exact_mod_cast height_pos r
  exact ⟨ht.1,ht.2.trans (by unfold scale;nlinarith)⟩

theorem local_sparse (r : ℕ) (b : Bool) (hz : 0 < z) (hh : z ≤ step r) :
    Sparse lookup b (localValue r) z (2^height r) :=
  (local_agree r).sparse (both_sparse (packet_bin r) (Nat.two_pow_pos _) hz b)
    ⟨hz.le,by linarith [(step_range r).2]⟩

theorem short_lookup (r : ℕ) : Computes (lookup (r := r)) (height r+1) :=
  computes_column_count _ ((Fintype.card_range_le _).trans
    ((Fintype.card_fin _).le.trans (lt_two_height _).le))

theorem contrast (hm : 3 ≤ m) :
    let r := 8*m+1
    let f := lookup (r := r)
    (bitMatrix f).rank = r ∧ Computes f (height r+1) ∧
      (∀ b, MenuBound f b (2^(height r+1))) ∧
      Ready f (raw r) (64*scale r) ∧ Invariant (bitMatrix f) (raw r) ∧
      Ready f (localValue r) (64*scale r) ∧ Invariant (bitMatrix f) (localValue r) ∧
      ∀ b z, 0 < z → z ≤ step r →
        Far f b (raw r) z (2^m) ∧ Sparse f b (localValue r) z (2^height r) := by
  refine ⟨lookup_rank _,short_lookup _,fun b =>
    (covers_iff_menu _ b (Nat.two_pow_pos _)).mp ((short_lookup _).covers b),
    raw_ready _,raw_invariant _,local_ready _,local_invariant _,?_⟩
  exact fun b _ hz hh => ⟨raw_far hm hz hh b,local_sparse _ b hz hh⟩

end LogRank.Corners
