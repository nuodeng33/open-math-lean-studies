module

public import TensorFrontiers.TR10.Degeneration

/-! Per-format decision and the exact limiting value of the power-direction menus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact Set StructureCompetition Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10


namespace Projection

variable (d n r : ℕ)

def feasible : Test (Slot d n r) :=
  (PairExpr.bounded (input d n r)).both
    ((PairExpr.symm (input d n r)).both (inBorder d n r))

def body : Test (Slot d n r) :=
  (feasible d n r).implies (nearBorder d n r)

def table : Test (Slot d n r) :=
  (Test.leZero (-MvPolynomial.X (level d n r))).both
    (Test.everyBlock (labels (target d n r)) (body d n r))

theorem feasible_sound : (feasible d n r).Sound :=
  (Test.each_sound fun _ => Test.leZero_sound _).both
    ((Test.each_sound fun _ => Test.each_sound fun _ => Test.eqZero_sound _).both
      (inBorder_sound d n r))

theorem body_sound : (body d n r).Sound :=
  (feasible_sound d n r).implies (nearBorder_sound d n r)

theorem table_sound : (table d n r).Sound :=
  (Test.leZero_sound _).both ((body_sound d n r).everyBlock _)

variable {d n r}

theorem feasible_iff (u : Slot d n r → ℝ) :
    (feasible d n r).accepts u ↔ tRead u ∈ arena d n r := by
  simp only [feasible,Test.both,PairExpr.bounded_iff,PairExpr.symm_iff,inBorder_iff]
  rfl

def changeT (u : Slot d n r → ℝ) (T : Tensor d n) : Slot d n r → ℝ
  | some (some (.inl a,b)) => if b then (T a).im else (T a).re
  | k => u k

theorem change_fixed (u : Slot d n r → ℝ) T :
    Test.Fixed (labels (target d n r)) u (changeT u T) := by
  rintro (_|(_|⟨a|a,b⟩)) hi
  · rfl
  · rfl
  · exact (hi ((mem_labels _ _).mpr ⟨(a,b),rfl⟩)).elim
  rfl

theorem change_read (u : Slot d n r → ℝ) T : tRead (changeT u T) = T := by
  funext a
  simp [tRead,input,target,PairExpr.read,changeT]

theorem table_iff (hd : 0 < d) (u : Slot d n r → ℝ) :
    (table d n r).accepts u ↔ defect d n r ≤ u (level d n r) := by
  obtain ⟨T,hT,he,hmax⟩ := defect_max hd n r
  have hu : (Test.leZero (-MvPolynomial.X (level d n r))).accepts u ↔ 0 ≤ u (level d n r) := by
    simp [Test.leZero]
  change ((Test.leZero (-MvPolynomial.X (level d n r))).accepts u ∧
    (Test.everyBlock (labels (target d n r)) (body d n r)).accepts u) ↔ _
  rw [hu, Test.everyBlock_iff (body_sound d n r)]
  have aux (v) (hv : Test.Fixed (labels (target d n r)) u v) (ht : 0 ≤ u (level d n r)) :
      (body d n r).accepts v ↔
      (tRead v ∈ arena d n r →
        Metric.infDist (tRead v) (Set.range (powers d (n := n) (r := r))) ≤ u (level d n r)) := by
    have heq : v (level d n r) = u (level d n r) := hv _ (by simp [target,level])
    change ((feasible d n r).accepts v → (nearBorder d n r).accepts v) ↔ _
    rw [feasible_iff,nearBorder_iff _ (by rwa [heq]),heq]
  constructor
  · rintro ⟨ht,h⟩
    have hh := (aux _ (change_fixed u T) ht).mp (h _ (change_fixed u T))
    rw [change_read] at hh
    exact he.symm.trans_le (hh hT)
  intro ht
  have hs := (defect_nonneg hd n r).trans ht
  exact ⟨hs,fun v hv => (aux _ hv hs).mpr fun h => (hmax _ h).trans ht⟩

end Projection

open Projection

/-- All dependence on the numerical tensor entries has been eliminated. -/
def obstruction (d n r : ℕ) := (table d n r).firstRoot (level d n r)

theorem exact_obstruction {d : ℕ} (hd : 0 < d) (n r : ℕ) :
    obstruction d n r = defect d n r := by
  apply Test.firstRoot_eq (table_sound d n r)
  intro t
  rw [table_iff hd, axis_self]

theorem integer_certificate {d : ℕ} (hd : 0 < d) (n r : ℕ) :
    ∃ q ∈ (table d n r).polynomials (level d n r), q ≠ 0 ∧
      q.eval₂ (Int.castRingHom ℝ) (defect d n r) = 0 := by
  apply Test.integer_root (table_sound d n r)
  intro t
  rw [table_iff hd, axis_self]

/-- For each fixed d,n, evaluate a finite list of entirely closed sign tests. -/
def passes (d n : ℕ) : Prop :=
  ∀ r : Fin (Fintype.card (Word d n) + 1),
    (table d n r.val).accepts (axis (level d n r.val) 0)

theorem passes_iff {d : ℕ} (hd : 0 < d) (n : ℕ) :
    passes d n ↔ Comon d n := by
  rw [comon_iff_zero hd, passes]
  constructor
  · intro h r hr
    have hh := h ⟨r, Nat.lt_succ_of_le hr⟩
    rw [table_iff hd, axis_self] at hh
    exact le_antisymm hh (defect_nonneg hd n r)
  intro h r
  rw [table_iff hd, axis_self, h _ (Nat.le_of_lt_succ r.isLt)]

theorem obstruction_limit {d : ℕ} (hd : 0 < d) (n r : ℕ) :
    Tendsto (fun j => W (menus d n r) (arena d n r) j) atTop (𝓝 (obstruction d n r)) := by
  rw [exact_obstruction hd]
  exact menu_limit hd n r

end TensorFrontiers.TR10
