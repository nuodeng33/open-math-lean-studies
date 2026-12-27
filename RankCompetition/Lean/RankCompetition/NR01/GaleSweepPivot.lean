module

public import RankCompetition.NR01.GaleSweepBatch

/-!
Each possible pair at the first visited pivot is checked in one of its two orientations. Both directions give cycles of the same type.
-/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Gale.Sweep.Raw

structure Pivot where
  x : ℕ
  flip : ℕ

def neighbor (d : Deck) (x k : ℕ) := dst (arc (line d x) k)

def triple (d : Deck) (v a i b u w : ℕ) : State :=
  let q := write d (tile d a) a i 0
  let first := arc (line d i) u
  let second := arc (line d i) w
  ⟨a,b,drop (drop (drop v i) a) b,
    pos first ||| pos second, pos first &&& neg second, 0, write d q i b 1⟩

def checkPair (d : Deck) (v x u w : ℕ) (next : State → Bool) : Bool :=
  let a := neighbor d x u
  let b := neighbor d x w
  a == b || !(isFree v a) || !(isFree v b) || next (triple d v a x b u w)

def pairOrder (d : Deck) (v : ℕ) (y : Pivot) (next : State → Bool) (i k : ℕ) : Bool :=
  if i < k then
    if y.flip.testBit (5*i+k) then checkPair d v y.x k i next
    else checkPair d v y.x i k next
  else true

def atPivot (d : Deck) (v : ℕ) (y : Pivot) (next : State → Bool) :=
  five (fun i => five (pairOrder d v y next i))

def chain (d : Deck) (next : State → Bool) : ℕ → List Pivot → Bool
  | v, [] => decide (count v < 25)
  | v, y::ys => atPivot d v y next && chain d next (drop v y.x) ys

def checked (p : Plan) (ys : List Pivot) := chain p.deck (run p 28) (bits p.deck.size) ys

def residual (p : Plan) (ys : List Pivot) (qs : List ℕ) :=
  chain p.deck (reduce p qs 28) (bits p.deck.size) ys

theorem checkPair_mono {d : Deck} {v x i k : ℕ} {f g : State → Bool}
    (h : checkPair d v x i k f) (hg : ∀ s, f s → g s) : checkPair d v x i k g := by
  simp only [checkPair,Bool.or_eq_true] at h ⊢
  exact h.imp_right (hg _)

theorem chain_mono {d : Deck} {v : ℕ} {ys : List Pivot} {f g : State → Bool}
    (h : chain d f v ys) (hg : ∀ s, f s → g s) : chain d g v ys := by
  induction ys generalizing v with
  | nil => exact h
  | cons y ys ih =>
    rw [chain,Bool.and_eq_true] at h ⊢
    refine ⟨five_mono h.1 ?_,ih h.2⟩
    intro i hi
    refine five_mono hi ?_
    intro k hk
    unfold pairOrder at hk ⊢
    by_cases hi : i < k
    · rw [ite_eq_left hi] at hk ⊢
      by_cases he : y.flip.testBit (5*i+k)
      · rw [ite_eq_left he] at hk ⊢
        exact checkPair_mono hk hg
      rw [ite_eq_right he] at hk ⊢
      exact checkPair_mono hk hg
    rw [ite_eq_right hi]

theorem finish {p : Plan} {ys : List Pivot} {qs : List ℕ} (hq : Ready p qs)
    (hr : residual p ys qs) : checked p ys :=
  chain_mono hr (fun _ h => hq.solved h)

theorem raw {p : Plan} {ys : List Pivot} (hr : residual p ys []) : checked p ys :=
  finish (qs:=[]) (by intro t ht; simp at ht) hr

end RankCompetition.NR01.Gale.Sweep.Raw
