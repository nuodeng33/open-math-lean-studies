import KSFullTagGroup

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

def kind : Vertex → Bool := ![false,false,false,true,true,false,false,true]

def selects : KSGrid.Shape → Bool × Bool
  | .base => (false,false)
  | .fst => (true,false)
  | .snd => (false,true)
  | .both => (true,true)

def upper : Bool → Bool → (Four → ℤ)
  | false,false => ![0,0,1,1]
  | false,true  => ![1,-1,0,0]
  | true,false  => ![1,0,0,1]
  | true,true   => ![0,-1,-1,0]

def lower : Bool → Bool → (Four → ℤ)
  | false,false => ![1,1,0,0]
  | false,true  => ![0,0,-1,1]
  | true,false  => ![1,0,0,-1]
  | true,true   => ![0,1,-1,0]

def position : KSGrid.Shape → Four
  | .both => 2
  | _ => 3

theorem firstFormula (b k : Bool) (x : Ambient Four) : line (upper b k) x = first b k x := by
  cases b <;> cases k <;>
    simp [lineApply,upper,first,Fin.sum_univ_four,sub_eq_add_neg]

theorem secondFormula (b k : Bool) (x : Ambient Four) : line (lower b k) x = second b k x := by
  cases b <;> cases k <;>
    simp [lineApply,lower,second,Fin.sum_univ_four,sub_eq_add_neg]

theorem covers (b : Bool) (s : Vertex) (i : Four) :
    (vertex b s).free i = false ↔
      ((selects (KSGrid.shape s)).1 = true ∧ position (KSGrid.shape s) = i) ∨
      ((selects (KSGrid.shape s)).2 = true ∧ 3 = i) := by
  cases b <;> fin_cases s <;> fin_cases i <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem firstRow (b : Bool) (s : Vertex)
    (h : (selects (KSGrid.shape s)).1 = true) :
    (vertex b s).chart.rows (position (KSGrid.shape s)) = upper b (kind s) := by
  revert h
  cases b <;> fin_cases s <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem secondRow (b : Bool) (s : Vertex)
    (h : (selects (KSGrid.shape s)).2 = true) :
    (vertex b s).chart.rows 3 = lower b (kind s) := by
  revert h
  cases b <;> fin_cases s <;> decide +kernel

def test {G : Type*} [AddCommGroup G] (b k : Bool) (s : KSGrid.Shape)
    (P : G → Prop) (x : Four → G) :=
  ((selects s).1 = true → P (first b k x)) ∧
  ((selects s).2 = true → P (second b k x))

theorem drawn (b : Bool) (s : Vertex) (P : Pair → Prop) (x : Ambient Four) :
    (∀ i, (vertex b s).free i = false → P (applyRows (vertex b s).chart.rows x i)) ↔
      test b (kind s) (KSGrid.shape s) P x := by
  have a (h : (selects (KSGrid.shape s)).1 = true) :
      applyRows (vertex b s).chart.rows x (position (KSGrid.shape s)) =
        first b (kind s) x := by
    change line ((vertex b s).chart.rows (position (KSGrid.shape s))) x = _
    rw [firstRow b s h,firstFormula]
  have c (h : (selects (KSGrid.shape s)).2 = true) :
      applyRows (vertex b s).chart.rows x 3 = second b (kind s) x := by
    change line ((vertex b s).chart.rows 3) x = _
    rw [secondRow b s h,secondFormula]
  constructor
  · intro k
    constructor
    · intro e
      rw [←a e]
      exact k _ ((covers b s _).mpr (.inl ⟨e,rfl⟩))
    intro e
    rw [←c e]
    exact k _ ((covers b s _).mpr (.inr ⟨e,rfl⟩))
  intro h i e
  rcases (covers b s i).mp e with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [a k]
    exact h.1 k
  rw [c k]
  exact h.2 k

end
end KSTag