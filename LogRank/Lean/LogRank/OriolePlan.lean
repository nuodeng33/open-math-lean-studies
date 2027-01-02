module

public import LogRank.RillRunGrade
public import LogRank.OrioleScheduleBase
public import LogRank.RillRunEnergy

/-! One physical base throughout the run. The auxiliary regularization may still vary from block to block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


def energy (n : ℕ) := 64*n+500
def output (n : ℕ) := 64*(n+10)
def rounds (n : ℕ) := 32*n+1
def size (n : ℕ) := 512*n^2
def tally (n : ℕ) := (64*n+137)/131
def radius (n B : ℕ) (c : ℝ) (t : ℕ) := (B:ℝ)^100 * (c^(2*n+9))^t

structure Plan (z₀ n p s B k : ℕ) (c : ℝ) : Prop extends Parameters p s B where
  stage : 8 ≤ z₀
  exactRoot : n = z₀^2
  many : 2^(4096*n) ≤ p
  deep : 2^(2^40*n^2) ≤ s
  count : k = size n*p
  room : 2*(k:ℝ) ≤ c^(n+1)
  root : c^n = (s:ℝ)
  high : (2:ℝ)^6400 ≤ c
  bound : 2^400*((n:ℝ)+1)^6 ≤ c
  wide : (2*n^2*grades n)^(rounds n*p) ≤ B
  price : 2^(256*k) ≤ B

end LogRank.Oriole
