module

public import StructureCompetition.Physical45.EquationsPure

/-! The pure rows determine the quintic constant, the sextic and the two residuals. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

structure Incidence (z : Marks45.Chart) (w : Cubic) : Prop where
  roots : 0 < discriminant z
  center : AtShape (lo z)
  rows : Rows z.1 (hi z) (lo z) w

lemma incidence_iff (z : Marks45.Chart) (w : Cubic) :
    Incidence z w ↔ 0 < discriminant z ∧ shape 0 z = centralShape ∧ model 0 z = nil w := by
  rw [pure_iff,rows_iff]
  exact ⟨fun h => ⟨h.roots,h.center,h.rows⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

structure PureSolve (u : Eleven) (f g : ℕ → ℝ) : Prop where
  g0 : g 0 = -1
  g1 : g 1 = -1
  g2 : g 2 = 0
  g3 : g 3 = 1
  g4 : g 4 = -1
  g5 : g 5 = 1
  f0 : f 0 = 4
  f1 : f 1 = 3
  f2 : f 2 = 0
  f3 : f 3 = -1
  f4 : f 4 = 0
  f5 : f 5 = 1
  f6 : f 6 = 1
  a : u 8 = -1
  r : u 9 = -5
  s : u 10 = 3

lemma solve_pure {u : Eleven} {f g : ℕ → ℝ} {w : Cubic}
    (h : Rows u f g w) (h0 : AtShape g) (h1 : g 5 = 1)
    (h2 : f 5 = -u 8) (h3 : f 6 = 1) :
    PureSolve u f g := by
  obtain ⟨g4,g3,g2,g1⟩ := h0
  have e2 := h.r8
  have e3 := h.r12
  have e4 := h.r16
  have e5 := h.r20
  have e6 := h.r24
  have e7 := h.r28
  have e8 := h.r32
  have e9 := h.r36
  have e10 := h.r40
  norm_num [g4,g3,g2,g1,h1,h3] at e2 e3 e4 e5 e6 e7 e8 e9 e10
  have f5 : f 5 = 1 := by linarith only [e10]
  have f4 : f 4 = 0 := by linarith only [e9,f5]
  have f3 : f 3 = -1 := by linarith only [e8,f4,f5]
  have f2 : f 2 = 0 := by linarith only [e7,f3,f4]
  norm_num [f2,f3,f4,f5] at e2 e3 e4 e5 e6
  have g0 : g 0 = -1 := by linarith only [e4,e5]
  have f1 : f 1 = 3 := by linarith only [e6,g0]
  have f0 : f 0 = 4 := by linarith only [e4,f1]
  exact ⟨g0,g1,g2,g3,g4,h1,f0,f1,f2,f3,f4,f5,h3,by linarith only [h2,f5],
    by linarith only [e3,g0,f0],by linarith only [e2,f1]⟩

lemma Incidence.pure {z : Marks45.Chart} {w : Cubic} (h : Incidence z w) :
    PureSolve z.1 (hi z) (lo z) :=
  solve_pure h.rows h.center (head_5 h.roots).1
    (by rw [(head_5 h.roots).2];ring) (by rw [(head_6 h.roots).2];ring)

end
end StructureCompetition.Physical45.Radial
