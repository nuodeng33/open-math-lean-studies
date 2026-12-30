import KSFullOuterIndependent

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B]

abbrev Endo (B : Type*) := Matrix B B ℤ

def applyRows (M : Endo B) : Ambient B →L[ℂ] Ambient B :=
  ContinuousLinearMap.pi fun i => line (M i)

def latticeRows (M : Endo B) : Lattice B →+ Lattice B where
  toFun a i := act (M i) a
  map_zero' := by funext j;simp
  map_add' := by intro a b;funext j;simp

omit [DecidableEq B] in
theorem read (M : Endo B) (x : Ambient B) (i : B) :
    applyRows M x i = ∑ j, (M i j:ℂ) • x j := lineApply _ _

omit [DecidableEq B] in
theorem onLattice (M : Endo B) (a : Lattice B) :
    applyRows M (embed a) = embed (latticeRows M a) :=
  funext fun j => latticeLine (M j) a

omit [Fintype B] [DecidableEq B] in
theorem embedInjective : Function.Injective (embed (B:=B)) := by
  intro x y h
  exact funext fun i => displacementInjective (congrFun h i)

omit [DecidableEq B] in
theorem rowsMultiply (M N : Endo B) (x : Ambient B) :
    applyRows M (applyRows N x) = applyRows (M*N) x := by
  funext i
  simp only [read,smul_sum,smul_smul,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_smul]
  rw [sum_comm]

theorem timesRows (n : ℕ) (x : Ambient B) :
    applyRows ((n:ℤ) • (1:Endo B)) x = (n:ℂ) • x := by
  funext i
  simp only [read,Matrix.smul_apply,Matrix.one_apply]
  simp [ite_smul]

theorem timesRowsZ (n : ℕ) (x : Lattice B) :
    latticeRows ((n:ℤ) • (1:Endo B)) x = n • x := by
  apply embedInjective
  rw [←onLattice,timesRows,embedNat]

structure Frame (B : Type*) [Fintype B] [DecidableEq B] where
  rows : Endo B
  reverse : Endo B
  n : ℕ
  hn : 0<n
  rp : rows*reverse = (n:ℤ) • 1
  pr : reverse*rows = (n:ℤ) • 1

namespace Frame
variable (F : Frame B)

theorem right (x : Ambient B) :
    applyRows F.rows (applyRows F.reverse x) = (F.n:ℂ) • x := by
  rw [rowsMultiply,F.rp,timesRows]

theorem left (x : Ambient B) :
    applyRows F.reverse (applyRows F.rows x) = (F.n:ℂ) • x := by
  rw [rowsMultiply,F.pr,timesRows]

theorem rightZ (a : Lattice B) :
    latticeRows F.rows (latticeRows F.reverse a) = F.n • a := by
  apply embedInjective
  rw [←onLattice,←onLattice,F.right,embedNat]

end Frame
end
end KSOuter