import KSFullCSCommutator

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev Complexes (N : Type*) [Fintype N] [DecidableEq N] :=
  Sec N × (C → Sec N) × (C → C → Sec N)
abbrev Ops (N : Type*) [Fintype N] [DecidableEq N] := AddMonoid.End (Complexes N)
variable {A : Forms N}

def bar (a : smooth A) (J : M ℝ) : Ops N where
  toFun X := (0,fun i => anti a J i X.1,fun i j => anti a J i (X.2.1 j) - anti a J j (X.2.1 i))
  map_zero' := by ext <;> simp
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0:Sec N) = 0 + 0
      rw [zero_add]
    · exact funext fun i => map_add (anti a J i) X.1 Y.1
    funext i j
    change anti a J i (X.2.1 j + Y.2.1 j) - anti a J j (X.2.1 i + Y.2.1 i) = _
    rw [map_add,map_add,add_sub_add_comm]
    rfl

theorem barSquare (a : smooth A) (J : M ℝ) (X : Complexes N) :
    (bar a J * bar a J) X = (0,0,fun i j => mixed a J i j * X.1) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact funext fun i => map_zero (anti a J i)
  exact funext fun i => funext fun j => antiCommutator a J i j X.1

def readSquare (f : Ops N) (i j : C) := (f (1,0,0)).2.2 i j

theorem readBar (a : smooth A) (J : M ℝ) (i j : C) :
    readSquare (bar a J * bar a J) i j = mixed a J i j := by rw [readSquare,barSquare]; exact mul_one _

theorem detectsBar (a : smooth A) (J : M ℝ)
    (e : ∀ i j, readSquare (bar a J * bar a J) i j = 0) :
    bar a J * bar a J = 0 := by
  have p (i j) : mixed a J i j = 0 := by rw [←readBar]; exact e i j
  apply AddMonoidHom.ext
  intro X
  refine (barSquare a J X).trans ?_
  simp only [p,zero_mul]
  rfl

end
end KSChern
