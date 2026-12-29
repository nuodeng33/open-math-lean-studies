module

public import LogRank.RootTableRigidity

/-! Leave room to increase the dimension of a Gram mask by an arbitrary prescribed factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

variable [Nonempty X] [Nonempty Y]

omit [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem Realizes.widen (h : Realizes f u z T) (hu : u ≤ m) :
    Realizes f m z T := by
  obtain ⟨Z,U,_,_,C,D,A,hr,hw⟩ := h
  exact ⟨Z,U,inferInstance,inferInstance,C,D,A,
    hr.trans (Nat.pow_le_pow_right (by decide) hu),hw⟩

omit [Fintype I] in
theorem high_cap (f : X → Y → Bool) (u : ℕ) (ht : 0 ≤ t) :
    high f u t ≤ log (Fintype.card Y) := by
  obtain ⟨z,hz,_⟩ := initial (f := f) le_rfl u
  apply csSup_le (s := scores f u t)
    ⟨score z t univ,_,inferInstance,z,univ,hz,univ_nonempty,rfl⟩
  rintro _ ⟨I,_,v,T,h,hn,rfl⟩
  exact h.bound hn ht

def rounds (r : ℕ) := 4+4*height r

omit [Fintype I] in
theorem window (hr : (commMatrix f).rank ≤ r) (b : ℕ) (ht : 0 < t) :
    ∃ j < rounds r, high f (j*b+b) t ≤ high f (j*b) t + t*log 2 := by
  by_contra! h
  have hj (j : ℕ) (hj : j ≤ rounds r) :
      high f 0 t + j * (t * log 2) ≤ high f (j*b) t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hi := ih (by omega)
      have he := h j (by omega)
      rw [Nat.succ_mul,Nat.cast_succ]
      linarith only [hi,he]
  have hle := (hj _ le_rfl).trans (high_cap _ _ ht.le)
  have hor := origin f 0 ht.le hr
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith only [Signal.log_two_lb]
  unfold rounds at hle
  push_cast at hle
  linarith only [hle,hor,ht,mul_le_mul_of_nonneg_left hl ht.le,
    mul_le_mul_of_nonneg_left hl (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) (height r)))]

end LogRank.RootTable
