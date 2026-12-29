module

public import LogRank.TallyFrom

/-! Exact linear extraction for either color covering number, preserving the entire available rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {a : Bool}

theorem rank_square [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (I : Finset X) (J : Finset Y) (l : Fin m ↪ X) (e : Fin m ↪ Y)
    (hi : (↑I : Set X) ⊆ Set.range l) (hj : (↑J : Set Y) ⊆ Set.range e)
    (hr : dim f I J = (commMatrix f).rank) :
    (commMatrix (fun i j => f (l i) (e j))).rank = (commMatrix f).rank := by
  have hu (i : I) : ∃ u, l u = i.val := hi i.property
  have hv (j : J) : ∃ v, e v = j.val := hj j.property
  choose u hu using hu
  choose v hv using hv
  apply le_antisymm (rank_pullInputs f l e)
  have ht := rank_pullInputs (fun i j => f (l i) (e j)) u v
  simp only [hu,hv] at ht
  exact hr.ge.trans ht

variable [Fintype X] [Fintype Y]

/-- Every prescribed full-rank corner fits in a maximum-depth square. -/
theorem through (hn : 0 < n) (ha : ¬ Covers f a (2^(4*n+6)))
    {I : Finset X} {J : Finset Y} (p : Frame f univ univ I J)
    (hr : I.card ≤ 2^n) : Found f I J n := by
  obtain _ | t := n
  · omega
  apply found_iff.mpr
  intro h
  exact ha ((h.cover (s := 0) (b := 2*(t+1)+4) p Subset.rfl Subset.rfl hr
    (p.eq.ge.trans hr) le_rfl le_rfl (by positivity) le_rfl a).mono
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- In the high-rank case use any full minor. -/
theorem high (hn : 0 < n) (hr : 2^n ≤ (commMatrix f).rank) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      (commMatrix (fun i j => f (l i) (e j))).rank = 2^n ∧
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 := by
  obtain ⟨l,e,he⟩ := Evasive.minor hr
  let F := fun i j => f (l i) (e j)
  refine ⟨l,e,he,le_antisymm (Evasive.upper _) (Nat.succ_le_of_lt (lt_of_not_ge ?_))⟩
  intro h
  have hh := Evasive.total ((computes_iff F).mpr h)
  have hl := Evasive.rank_twice F
  rw [show (commMatrix F).rank = 2^n from he] at hl
  have hp : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  omega

/-- A single restriction attains both the full possible depth and the
largest rank allowed by the two dimensions and the ambient rank. -/
theorem witness (hn : 0 < n) (ha : ¬ Covers f a (2^(4*n+6))) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      (commMatrix (fun i j => f (l i) (e j))).rank = min (2^n) (commMatrix f).rank ∧
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 := by
  by_cases hr : 2^n ≤ (commMatrix f).rank
  · rw [min_eq_left hr]
    exact high hn hr
  have hk := (lt_of_not_ge hr).le
  rw [min_eq_right hk]
  obtain ⟨I,J,p,hi⟩ := first f
  obtain ⟨l,e,hl,he,hd⟩ := through hn ha p (hi.trans_le hk)
  exact ⟨l,e,rank_square _ _ _ l e hl he (p.core.trans hi),hd⟩

end LogRank.Tally
