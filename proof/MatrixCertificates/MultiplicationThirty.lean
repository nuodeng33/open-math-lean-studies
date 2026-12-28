module

public import Mathlib.Tactic

@[expose] public section

/-! The degree-30 chart. Lists store exact coefficients, constant term first.
Products use the standard untruncated convolution a·b + X·(tail a)·b. -/
namespace MultiplicationBudget.Degree30

def padd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: padd as bs

def pscale {R : Type*} [Mul R] (a : R) (b : List R) := b.map (a * ·)

def pmul {R : Type*} [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a::as, b => padd (pscale a b) (0 :: pmul as b)

def chartList {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) : List R :=
  let q0 : List R := [1]
  let q1 : List R := [0,1]
  let q2 := pmul q1 q1
  let q4 := pmul (padd q2 (pscale (p 0) q1)) (padd q2 (pscale (p 1) q1))
  let q8 := pmul (padd (padd q4 (pscale (p 2) q1)) (pscale (p 3) q2)) (padd (padd q4 (pscale (p 4) q1)) (pscale (p 5) q2))
  let q10 := pmul (padd q2 (pscale (p 6) q1)) (padd (padd (padd q8 (pscale (p 7) q1)) (pscale (p 8) q2)) (pscale (p 9) q4))
  let q20 := pmul (padd (padd (padd (padd q10 (pscale (p 10) q1)) (pscale (p 11) q2)) (pscale (p 12) q4)) (pscale (p 13) q8)) (padd (padd (padd (padd q10 (pscale (p 14) q1)) (pscale (p 15) q2)) (pscale (p 16) q4)) (pscale (p 17) q8))
  let q30 := pmul (padd (padd (padd (padd q10 (pscale (p 18) q1)) (pscale (p 19) q2)) (pscale (p 20) q4)) (pscale (p 21) q8)) (padd (padd (padd (padd (padd q20 (pscale (p 22) q1)) (pscale (p 23) q2)) (pscale (p 24) q4)) (pscale (p 25) q8)) (pscale (p 26) q10))
  (padd (padd (padd (padd (padd (padd (padd (pscale (p 27) q0) (pscale (p 28) q1)) (pscale (p 29) q2)) (pscale (p 30) q4)) (pscale (p 31) q8)) (pscale (p 32) q10)) (pscale (p 33) q20)) (pscale (p 34) q30))

def chart {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) (i : Fin 31) : R :=
  (chartList p)[i.val]?.getD 0

end MultiplicationBudget.Degree30
