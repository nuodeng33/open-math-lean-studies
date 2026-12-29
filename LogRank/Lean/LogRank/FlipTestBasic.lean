module

public import LogRank.PairedSampleSource
public import LogRank.LabelChange

/-! A public table of arbitrary flips, with row and column tags chosen after seeing the whole restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

abbrev Grid (d : ℕ) := Fin (2^d) → Fin (2^d) → Bool

def lift (f : X → Y → Bool) (H : Grid d) : X × Fin (2^d) → Y × Fin (2^d) → Bool :=
  fun x y => f x.1 y.1 ^^ H x.2 y.2

abbrev Tagged (Z : Type) (d : ℕ) := Z × Fin (2^d) × Fin (2^d)

def rowTag (l : Z → X) (z : Tagged Z d) := (l z.1,z.2.1)
def colTag (e : Z → Y) (z : Tagged Z d) := (e z.1,z.2.2)

def mask (F : X → Y → Bool) (H : Grid d)
    (u : X → Fin (2^d)) (v : Y → Fin (2^d)) (x : X) (y : Y) :=
  F x y ^^ H (u x) (v y)

def bound (r d : ℕ) := 2*(r+1)*(2^d+1)

theorem lift_cap [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (H : Grid d) :
    (commMatrix (lift f H)).rank ≤ bound r d := by
  have hf : (bitMatrix (fun (x : X × Fin (2^d)) (y : Y × Fin (2^d)) =>
      f x.1 y.1)).rank ≤ r := (rank_pullInputs _ Prod.fst Prod.fst).trans hr
  have hh : (bitMatrix (fun (x : X × Fin (2^d)) (y : Y × Fin (2^d)) =>
      H x.2 y.2)).rank ≤ 2^d := (rank_pullInputs H Prod.snd Prod.snd).trans
        ((Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le)
  exact (Nat.le_succ _).trans (BlockLift.change_cap hf hh)

structure Range (a r n d m : ℕ) : Prop where
  min : 4 ≤ n
  hi : n ≤ a
  tags : 2*d ≤ n
  tiny : 2^(d+6)*(r+1) ≤ 2^n
  sample : m ≤ 2^n
  large : 3*2^n ≤ 4*m

def scale (a : ℕ) := 2*a+2

theorem Range.size (q : Range a r n d m) :
    Size (scale a) (bound r d) n m := by
  refine ⟨q.min,by have := q.hi;unfold scale;omega,?_,q.sample,q.large⟩
  apply le_trans _ q.tiny
  unfold bound
  rw [pow_add]
  have hh := Nat.mul_le_mul_left (2*(r+1))
    (show 2^d+1 ≤ 2^d*2 by have := Nat.two_pow_pos d;omega)
  exact (Nat.mul_le_mul_left 16 hh).trans_eq (by ring)

def easy (f : X → Y → Bool) (l : Z → X) (e : Z → Y)
    (n d : ℕ) (w : Fin m → Z) :=
  ∃ (H : Grid d) (u v : Fin m → Fin (2^d)),
    Computes (mask (sample f l e w) H u v) n

end LogRank.FlipTest
