import KSFullVeilBalance

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Grid := KSOuter.Lattice Four
abbrev Space := Ambient Four

def source (j : Bool) (a : Grid) (x : Space) (i : Four) : Input :=
  evaluate (forward j i) (fun z => (a z,x z))

def read (j : Bool) (s : Vertex) (i : Four) := (vertex j s).chart.rows i

theorem spectral (r : Four → ℤ) (a : Grid) (x : Space) :
    evaluate r (fun z => (a z,x z)) = (KSOuter.act r a,line r x) := by
  apply Prod.ext
  · change (∑ k, r k • (a k,x k)).1 = ∑ k, r k • a k
    simp [Fin.sum_univ_four]
  rw [lineApply]
  simp [evaluate,Int.cast_smul_eq_zsmul,Fin.sum_univ_four]

theorem atRow (j : Bool) (s : Vertex) (i : Four) (a : Grid) (x : Space) :
    evaluate (basis s i) (source j a x) =
      (KSOuter.act (read j s i) a,line (read j s i) x) := by
  unfold source
  rw [evaluate_mul,spectral]
  rfl

theorem wrapped (j : Bool) (s : Vertex) (t x : Space) (a : Grid)
    (p : (vertex j s).admissible a) (h : (vertex j s).onSupport t x) :
    restricted s (source j a (x-t)) := by
  intro i z
  have d : (vertex j s).free i = false := decide_eq_false (not_lt_of_ge z)
  rw [atRow]
  exact Prod.ext (p i d) (h i d)

def index (j : Bool) (s : Vertex) (i : active s) := read j s (KSOuter.take s i)

def entry (j : Bool) (s : Vertex) (a : Grid) (x : Space) (i : active s) : Input :=
  (KSOuter.act (index j s i) a,line (index j s i) x)

def stage (j : Bool) (s : Vertex) (a : Grid) (x : Space) :=
  signedSum s (fun i => phase j (entry j s a x i))

theorem stageEq (j : Bool) (s : Vertex) (a : Grid) (x : Space) :
    stage j s a x = charge j s (source j a x) := by
  simp only [charge,atRow,stage,entry,index]

theorem commonBoth (j : Bool) (a : Grid) (x : Space) :
    stage j 1 a x = stage j 0 a x := by rw [stageEq,stageEq,second,first]

theorem onTangent (j : Bool) (s : Vertex) (t x : Space) (a : Grid)
    (p : (vertex j s).admissible a) (h : (vertex j s).onSupport t x) :
    stage j s a (x-t) = stage j 0 a (x-t) := by
  rw [stageEq,stageEq,first,single j s _ (wrapped j s _ _ _ p h)]

end
end KSVeil