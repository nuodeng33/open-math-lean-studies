import KSFullHeightIdentify

namespace KSHeight
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def species (s t : Vertex) : Joint s t → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

def source (s t : Vertex) (v : Joint s t → Pair) : Data (Joint s t) Eight where
  row i := (pair s t).chart.rows ((pair s t).label i)
  seed := species s t
  dual := handed s t
  offset := v

theorem matching (s t : Vertex) (v : Joint s t → Pair) :
    (source s t v).slots = (pair s t).factors (jointSeeds s t) v (handed s t) := by
  funext i
  cases i <;> rfl

theorem evaluate (s t : Vertex) (v : Joint s t → Pair) (f g : Vec) :
    (source s t v).mass (Sum.elim f g) = KSHeight.mass false s f+KSHeight.mass true t g := by
  rw [Data.mass,Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change (coeff ((pair s t).chart.rows (.inl ((vertex false s).label i))) (Sum.elim f g))^2 = _
    rw [leftValue]
  refine sum_congr rfl fun i _ => ?_
  change (coeff ((pair s t).chart.rows (.inr ((vertex true t).label i))) (Sum.elim f g))^2 = _
  rw [rightValue]

theorem zeroMass (b : Bool) (s : Vertex) : KSHeight.mass b s 0 = 0 := by
  simp [mass,coeff]

theorem leftMass (s t : Vertex) (v : Joint s t → Pair) (k : Probe) :
    (source s t v).mass (left k) = KSHeight.mass false s (axis false k) := by
  rw [left,evaluate,zeroMass,add_zero]

theorem rightMass (s t : Vertex) (v : Joint s t → Pair) (k : Probe) :
    (source s t v).mass (right k) = KSHeight.mass true t (axis true k) := by
  rw [right,evaluate,zeroMass,zero_add]

theorem identify (s t u v : Vertex) (a : Joint s t → Pair) (b : Joint u v → Pair)
    (p : ∀ c : Eight → ℤ,
      (fixed (pair s t) c ↔ fixed (pair u v) c) ∧
      (fixed (pair s t) c → (source s t a).mass c = (source u v b).mass c)) :
    s=u ∧ t=v := by
  constructor
  · apply separates false
    · intro k
      exact (leftFixed s t k).symm.trans ((p (left k)).1.trans (leftFixed u v k))
    intro h
    have e := (p (left 0)).2 ((leftFixed s t 0).mpr h)
    rwa [leftMass,leftMass] at e
  apply separates true
  · intro k
    exact (rightFixed s t k).symm.trans ((p (right k)).1.trans (rightFixed u v k))
  intro h
  have e := (p (right 0)).2 ((rightFixed s t 0).mpr h)
  rwa [rightMass,rightMass] at e

end
end KSHeight