module

public import RankCompetition.TR05.JetTerminalHiddenSlots
public import RankCompetition.TR05.JetTerminalMeasure
public import RankCompetition.TR05.JetCircuitSeparation
public import RankCompetition.TR05.JetTerminalWeight

/-!
Use prescribed first differences on the high coordinates while leaving the
displayed terminal coefficients unchanged on the low coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit

namespace Hidden

variable {a b N u k L s : ℕ}

def diff (v : ℕ → Fin a → ℝ) : ℕ → Fin a → ℝ
  | 0 => v 0
  | m+1 => v (m+1) - v m

def leftData (f : Fin (a-s) → ℕ) (G : ℕ → Fin k → ℝ) (m : ℕ) (x : Fin a) : ℝ :=
  if h : x.val < k then G m ⟨x.val,h⟩ else diff (mark f) m x

def rightData (N : ℕ) (r : Fin L → ℕ) (m : ℕ) (y : Fin b) : ℝ :=
  if h : y.val < L then if N-1-m = r ⟨y.val,h⟩ then 1 else 0 else 0

def witness (b N : ℕ) (f : Fin (a-s) → ℕ) (G : ℕ → Fin k → ℝ) (r : Fin L → ℕ) :
    Seed (Fin a) (Fin b) :=
  ((fun x => package N fun i => leftData f G i.val x,
    fun y => package N fun i => rightData N r i.val y), (0,0))

variable (f : Fin (a-s) → ℕ) (G : ℕ → Fin k → ℝ) (r : Fin L → ℕ)

theorem read_left {m : ℕ} (hm : m < N) (x : Fin a) :
    dx (witness b N f G r) m x = leftData f G m x :=
  package_coeff N (fun i => leftData f G i.val x) ⟨m,hm⟩

theorem read_right {m : ℕ} (hm : m < N) (y : Fin b) :
    dy (witness b N f G r) m y = rightData N r m y :=
  package_coeff N (fun i => rightData N r i.val y) ⟨m,hm⟩

theorem low (ha : 0 < a) (hb : 0 < b) (hk : k ≤ a) (hl : L ≤ b) :
    Display (witness b N f G r) N (fun i => early ha 0 i.val) (fun j => early hb 0 j.val) G r := by
  constructor
  · intro m hm i
    have hv : (early ha 0 i.val).val = i.val := by
      simp only [early, zero_add, Nat.mod_eq_of_lt (i.isLt.trans_le hk)]
    rw [read_left _ _ _ hm, leftData,
      dite_eq_left (show (early ha 0 i.val).val < k by omega)]
    exact congrArg (G m) (Fin.ext hv)
  · intro m hm j
    have hv : (early hb 0 j.val).val = j.val := by
      simp only [early, zero_add, Nat.mod_eq_of_lt (j.isLt.trans_le hl)]
    rw [read_right _ _ _ hm, rightData,
      dite_eq_left (show (early hb 0 j.val).val < L by omega)]
    have he : (⟨(early hb 0 j.val).val, by omega⟩ : Fin L) = j := Fin.ext hv
    rw [he]

theorem high (hk : k ≤ s) (x : Fin a) (hx : s ≤ x.val) {m : ℕ} (hm : m < N) :
    upto (dx (witness b N f G r)) m x = mark f m x := by
  have ht : ¬ x.val < k := by omega
  induction m with
  | zero => rw [upto_zero, read_left _ _ _ hm, leftData, dite_eq_right ht, diff]
  | succ m ih =>
    rw [upto_succ, Pi.add_apply, ih (by omega), read_left _ _ _ hm, leftData,
      dite_eq_right ht, diff, Pi.sub_apply]
    abel

end Hidden

open Hidden

theorem hidden {a b N u k L s : ℕ} (ha : 0 < a) (hb : 0 < b) (hks : k ≤ s) (hs : s < a)
    (hl : L ≤ b) (hN : N = (a-s)+u) (hu : 0 < u) (huk : u < k) (hka : k ≤ a-s)
    (hroom : N*u+1 ≤ k*L) :
    ∃ (z : Seed (Fin a) (Fin b)) (d : Fin (u-1) → ℕ),
      (∀ i, 1 ≤ d i ∧ d i+1 < N) ∧
      (∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1) x = 0) ∧
      (∀ l, ∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1-d l) x = 0) ∧
      (∀ x : Fin a, s ≤ x.val → ∃ p < N, ∀ y : Fin a, s ≤ y.val →
        upto (dx z) p y = basisPoint x y) ∧
      LinearIndependent ℝ (fun l : Index N u => fun v : Fin k × Fin L =>
        piece z N d l (early ha 0 v.1.val,early hb 0 v.2.val)) := by
  obtain ⟨d,G,r,hi,hd,hr,hread⟩ := canRead N u k L hu huk (by omega) hroom
  obtain ⟨f,hf,hlt,hlast,hgap⟩ := vacancies hN hu d hi hd
  refine ⟨witness b N f G r, d, hd, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [high _ _ _ hks x hx (by omega)]
    exact mark_zero hlast x hx
  · intro l x hx
    rw [high _ _ _ hks x hx (by omega)]
    exact mark_zero (hgap l) x hx
  · intro x hx
    refine ⟨f (offset x hx), hlt _, fun y hy => ?_⟩
    rw [high _ _ _ hks y hy (hlt _)]
    exact mark_basis hf x hx y hy
  · have hz := low (N:=N) f G r ha hb (hks.trans hs.le) hl
    have he : (fun l : Index N u => fun v : Fin k × Fin L =>
        piece (witness b N f G r) N d l (early ha 0 v.1.val,early hb 0 v.2.val)) =
        observed (N:=N) (u:=u) d G r := by
      funext l v
      exact measure (by omega) hd hr hz l v
    rwa [he]

end RankCompetition.TR05.Jet.Terminal
