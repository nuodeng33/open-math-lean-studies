module

public import Mathlib.Tactic

@[expose] public section

/-! The degrees and real scalar counts of normalized factor templates.
Expansion of the finite set of six-gate strictly growing paths is checked
inside the kernel; there is no table of exceptional paths to trust. -/
namespace MultiplicationBudget.PivotCount

structure Step where
  i : ℕ
  j : ℕ
  deriving DecidableEq

def deg (ds : List ℕ) (s : Step) :=
  ds[s.i]?.getD 0 + ds[s.j]?.getD 0

def cost (s : Step) := (s.i-1) + (s.j-1)

def admissible (ds : List ℕ) (s : Step) : Prop :=
  0 < s.i ∧ s.i≤s.j ∧ s.j < ds.length ∧ ds.getLast?.getD 0 < deg ds s

/-- A normalization parameter is attached to each nonconstant lower generator
in each factor; the last generator has coefficient one in that factor. -/
inductive Grows : ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop where
  | stop (ds : List ℕ) (c : ℕ) : Grows 0 ds c ds c
  | step {n ds c out k} (s : Step) (allowed : admissible ds s)
      (rest : Grows n (ds ++ [deg ds s]) (c+cost s) out k) :
      Grows (n+1) ds c out k

def check : ℕ → List ℕ → ℕ → Bool
  | 0, ds, c => decide (32 < ds.getLast?.getD 0 → c+ds.length < ds.getLast?.getD 0 + 1)
  | n+1, ds, c =>
    (List.range ds.length).all fun i =>
    (List.range ds.length).all fun j =>
      let s : Step := ⟨i,j⟩
      if 0 < i ∧ i ≤ j ∧ ds.getLast?.getD 0 < deg ds s then
        check n (ds ++ [deg ds s]) (c+cost s) else true

theorem sound {n ds c out k} (prog : Grows n ds c out k) (hc : check n ds c = true) :
    32 < out.getLast?.getD 0 → k+out.length < out.getLast?.getD 0+1 := by
  induction prog with
  | stop ds c => exact of_decide_eq_true hc
  | @step n ds c out k s allowed rest ih =>
    obtain ⟨hi,hij,hj,hd⟩ := allowed
    rw [check,List.all_eq_true] at hc
    have h := hc s.i (List.mem_range.mpr (lt_of_le_of_lt hij hj))
    rw [List.all_eq_true] at h
    have hh := h s.j (List.mem_range.mpr hj)
    cases s
    simp only [hi,hij,hd, and_self, ite_true] at hh
    exact ih hh

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem six_parameter_bound {out : List ℕ} {k : ℕ}
    (h : Grows 6 [0,1] 0 out k) (high : 32 < out.getLast?.getD 0) :
    k+out.length < out.getLast?.getD 0+1 :=
  sound h (by decide +kernel) high

end MultiplicationBudget.PivotCount
