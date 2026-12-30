import HurwitzBudget
namespace Hurwitz

structure Spectrum where
  tag : ℕ
  mult : List ℕ

def first (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | n::l => i*n + first (i+1) l

def numerator (s : Spectrum) : ℤ :=
  (s.mult.length : ℤ) * (8 - (s.mult.headD 0 : ℤ)) - 2 * first 0 s.mult

def read (s : Spectrum) : Entry :=
  ⟨8 - s.mult.headD 0, numerator s / (s.mult.length : ℤ), s.tag⟩

def flip (a : Entry) : Entry := ⟨a.moved, -a.bias, a.tag⟩

def check (s : Spectrum) : Bool := decide
    (0 < s.mult.length ∧ s.mult.sum = 8 ∧
      (s.mult.length : ℤ)* (read s).bias = numerator s ∧
      allowed (read s) ∧ allowed (flip (read s)))

theorem good_of_check {s : Spectrum} (h : check s = true) :
    s.mult.sum = 8 ∧ (s.mult.length : ℤ)*(read s).bias = numerator s ∧
      allowed (read s) ∧ allowed (flip (read s)) := by
  unfold check at h
  exact (of_decide_eq_true h).2

end Hurwitz
