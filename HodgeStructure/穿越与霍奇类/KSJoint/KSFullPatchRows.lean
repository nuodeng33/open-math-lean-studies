import KSFullPatchParameters

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def ambientRow (b : Bool) (s : Vertex) (p : D) (i : Four) :=
  quotient (lambda (applyRows (vertex b s).chart.rows (centre p) i))

def factor : Pair →+ Surface where
  toFun u := quotient (lambda u)
  map_zero' := by
    have g : lambda 0=0 := by simp [lambda]
    rw [g,map_zero]
  map_add' := by intro x y;rw [Atlas.lambdaAdd,map_add]

theorem evaluate (b : Bool) (s : Vertex) (p : D) (i : Four) :
    ambientRow b s p i = ∑ j, basis s i j • onBase b p j := by
  change factor (applyRows (basis s*forward b) (centre p) i) =
    ∑ j, basis s i j • factor (applyRows (forward b) (centre p) j)
  rw [←rowsMultiply,KSOuter.read (basis s),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_smul_eq_zsmul,map_zsmul]

def rotated : Four → Four := ![2,3,0,1]

theorem direct (b : Bool) (p : D) :
    ambientRow b 0 p = onBase b p := by
  funext i
  rw [evaluate]
  fin_cases i <;> simp [basis,Fin.sum_univ_four]

theorem alternate (b : Bool) (p : D) :
    ambientRow b 1 p ∘ rotated = vector (tuple (onBase b p)).alternate := by
  funext i
  rw [Function.comp_apply,evaluate]
  fin_cases i <;>
    simp [basis,rotated,Fin.sum_univ_four,vector,tuple,KSLocal.Chart.alternate,KSLocal.Chart.c,
      KSLocal.Chart.d,KSLocal.Chart.y,KSLocal.Chart.z,sub_eq_add_neg]

def pairAt (v : KSLocal.Chart Surface) : Four → Surface × Surface :=
  ![(v.x,v.a),(v.x,v.b),(v.w,v.a),(v.w,v.b)]

theorem retained (b : Bool) (p : D) (i : Four) :
    (ambientRow b (single i) p 0,ambientRow b (single i) p 1) =
      pairAt (tuple (onBase b p)) i := by
  rw [evaluate,evaluate]
  fin_cases i <;> simp [basis,single,tuple,pairAt,Fin.sum_univ_four]

theorem atPoint (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k)
    (z : V) :
    let x := sectionAt b k p (KSGerm.spectators z)
    let term := values (sampleKeys b k p) z
    ambientRow b 0 x = vector term ∧
    ambientRow b 1 x ∘ rotated = vector term.alternate ∧
    ∀ i, (ambientRow b (single i) x 0,ambientRow b (single i) x 1) = pairAt term i := by
  dsimp only
  rw [tangent b k p h z,vecTuple]
  exact ⟨direct _ _,alternate _ _,retained _ _⟩

end
end KSPatch