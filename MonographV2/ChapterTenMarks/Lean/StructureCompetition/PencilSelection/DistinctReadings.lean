module

public import StructureCompetition.PencilSelection.SampleFormulas

/-!
# No other common product direction in the two-plane

ONE-DIRECTION-SHARED.md §3. The mixed test is open, requires no
bounds on possible operands and excludes the direction at infinity
separately. The first direction need only satisfy the two eliminants.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def sampleCell (w : FullGauge ℝ) (p q : FullTrace ℝ) (i j : ℕ) :=
  let t := sampleAt i
  let r := p.combine q 1 t
  if j < 4 then obstruction w.toGauge r.toTrace*t^j
  else cubicTest w r*t^(j-4)

def readingMatrix (w : FullGauge ℝ) (p q : FullTrace ℝ) : TenMatrix :=
  Matrix.of fun i j => sampleCell w p q i.val j.val

structure DistinctReadings (w : FullGauge ℝ) (p q : FullTrace ℝ) : Prop where
  atInfinity : obstruction w.toGauge q.toTrace ≠ 0
  invertible : (readingMatrix w p q).det ≠ 0

variable {w : FullGauge ℝ} {p q : FullTrace ℝ}

theorem readingMatrix_eq (w : FullGauge ℝ) (p q : FullTrace ℝ) :
    readingMatrix w p q = sampleMatrix (primary w p q) (secondary w p q) := by
  ext i j
  simp only [readingMatrix,sampleMatrix,Matrix.of_apply,sampleCell,sampleTerm]
  split <;> simp only [eval_mul,eval_pow,eval_X,primary_eval,secondary_eval]

theorem DistinctReadings.finite (h : DistinctReadings w p q)
    (hp : p.pass w) {t : ℝ} (ht : (p.combine q 1 t).pass w) : t = 0 := by
  have he := h.invertible
  rw [readingMatrix_eq] at he
  apply sample_unique (primary_degree w p q) (secondary_degree w p q) _ _ he
  · rw [primary_eval];exact ht.1
  · rw [secondary_eval];exact ht.2
  · rw [primary_eval,FullTrace.zero];exact hp.1
  rw [secondary_eval,FullTrace.zero];exact hp.2

def centerReadings (P : Prefix) : FullGauge ℝ := ⟨⟨0,0,0,0,0,-P.u,-P.v⟩,0,-P.h⟩

def memberReadings (m : ℝ) (u : Quad) (b : Rows) : FullTrace ℝ :=
  ⟨⟨m,u.a,u.b,u.c,u.d,b.p,b.i,b.j,b.x,b.y⟩,b.z⟩

def headReadings (z : SeedVector) :=
  let u := seedOperand z 7
  let v := seedOperand z 11
  memberReadings 1 (addQuad u v) (productRows (seedPrefix z) u v)

def lowReadings (z : SeedVector) :=
  let P := seedPrefix z
  let a := seedShort z 16
  memberReadings 0 (a.cross P) (pencilRows P a (seedShort z 23) (slot 15 z))

end
end StructureCompetition.PencilSelection
