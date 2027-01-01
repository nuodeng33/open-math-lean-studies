import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace KSPrym

abbrev Rows := List (ℤ × ℕ)

def count : Rows → ℤ → ℕ
  | [], _ => 0
  | (i,a)::t, d => (if i=d then a else 0) + count t d

def product (s t : Rows) : Rows :=
  s.flatMap (fun r => t.map fun q => (r.1+q.1, r.2*q.2))

def dual (s : Rows) : Rows := s.map fun r => (-r.1, r.2)
def fixedZero : Rows := [(-1,54),(0,16)]
def fixedMinus : Rows := [(2,5),(1,44),(0,21)]
def kernelZero : Rows := [(-1,1),(1,1)]
def kernelMinus : Rows := [(0,2)]

theorem at_zero (d : ℤ) :
    count (product fixedZero kernelZero) d =
      count [(-2,54),(-1,16),(0,54),(1,16)] d := by
  change count [(-2,54),(0,54),(-1,16),(1,16)] d = _
  simp only [count]
  omega

theorem at_minus (d : ℤ) :
    count (product fixedMinus kernelMinus) d =
      count [(2,10),(1,88),(0,42)] d := by
  rfl

theorem endomorphism (d : ℤ) :
    count (product fixedZero (dual fixedZero)) d =
      count [(-1,864),(0,3172),(1,864)] d := by
  change count [(0,2916),(-1,864),(1,864),(0,256)] d = _
  simp only [count]
  by_cases h : 0 = d <;> simp only [h, ite_true, ite_false] <;> omega

theorem kernel_end (d : ℤ) :
    count (product kernelZero (dual kernelZero)) d =
      count [(-2,1),(0,2),(2,1)] d := by
  change count [(0,1),(-2,1),(2,1),(0,1)] d = _
  simp only [count]
  by_cases h : 0 = d <;> simp only [h, ite_true, ite_false] <;> omega

end KSPrym