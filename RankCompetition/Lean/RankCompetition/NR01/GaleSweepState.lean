module

public import RankCompetition.NR01.GaleSweepDecode
public import RankCompetition.NR01.GaleSweepTrace
public import RankCompetition.NR01.GaleSweepPool
public import RankCompetition.NR01.GaleSweepWord

/-!
A valid path prefix and its unused suffix are invariants of the numerical transition. The size estimate uses distinct vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}
variable {d : Raw.Deck} {s : Raw.State} {p : Raw.Plan}

def trace (s : Raw.State) : Trace := ⟨s.one,s.two,s.three⟩

structure AtStep (E : Board) (L : ℕ) (X : ℕ → ℕ) (t : ℕ) (s : Raw.State) : Prop where
  here : t < L
  start : s.start = X 0
  last : s.last = X t
  tail : Live X L (t+1) s.live
  signs : Tracks E X t (trace s)
  letters : Prefix E X t s.word

theorem count_eq (x : ℕ) : Raw.count x = amount x := by
  have eq (k : ℕ) : Raw.slide (x &&& Raw.bank) k = total 196 (x &&& all) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Raw.slide,total,ih]
  exact congrArg (fun r : ℕ => r % 64) (eq 5)

theorem Fits.add (F : Fits E d) (hi : i < E.size) (hj : j < E.size)
    (q t : ℕ) : Raw.write d q i j t = record E q i j t := by
  rw [Raw.write,Raw.dual,F.tile i hi,F.tile j hj]
  rfl

theorem clear_bit (x j : ℕ) (hj : j < 32) (hx : get 196 x j = 0)
    (h : ∀ a < 32, get 196 x a < 2^195) : Present (Raw.clear x) j := by
  have he := (get_clear (w:=196) (t:=32) (by decide) h hj).mpr hx
  have hh := get_bit (show 0 < 196 by decide) (clear 196 32 x) j
  rw [add_zero,he] at hh
  exact hh.symm.trans (by decide)

theorem live_preserved {a : ℕ} (F : Fits E d) (H : Route E L X) (T : AtStep E L X t s)
    (ht : t+1 < L) (ha : a = lhs E X t) :
    Live X L (t+1+1) (remove s.live (X (t+1)) &&&
      Raw.clear (Raw.bank * (s.two &&& a) &&& d.cols)) := by
  subst a
  have hb : s.two &&& lhs E X t < 2^192 := Nat.and_le_right.trans_lt (E.fbound _)
  have he (j : ℕ) (hj : j < 32) :
      get 196 (Raw.bank * (s.two &&& lhs E X t) &&& d.cols) j =
        (s.two &&& lhs E X t) &&& get 196 d.cols j := by
    rw [get_and]
    change (get 196 (rep 196 32 * _) j &&& _) = _
    rw [get_rep_mul (hb.trans_le (by decide : (2:ℕ)^192 ≤ 2^196)) hj]
  intro l hl hu
  have hx := H.bound hu
  have hh : X l ≠ X (t+1) := fun hw => by have := H.inj _ hu _ ht hw; omega
  refine both.mpr ⟨live_remove hx (T.tail _ (by omega) hu) hh,clear_bit _ _ hx ?_ ?_⟩
  · rw [he _ hx,F.col _ (H.valid l hu)]
    exact T.signs.keep H (by omega) hu
  intro k hk
  rw [he _ hk]
  exact Nat.and_le_left.trans_lt (hb.trans_le (by decide))

end RankCompetition.NR01.Gale.Sweep
