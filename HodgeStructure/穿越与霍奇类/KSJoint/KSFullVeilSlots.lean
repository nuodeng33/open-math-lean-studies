import KSFullVeilCharge

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def turn (b : Bool) (z : ℂ) := if b then -z else z

theorem turnAdd (b : Bool) (x y : ℂ) : turn b (x+y) = turn b x + turn b y := by
  cases b <;> simp [turn,add_comm]

theorem turnSub (b : Bool) (x y : ℂ) : turn b (x-y) = turn b x - turn b y := by
  cases b <;> simp [turn,sub_eq_add_neg,add_comm]

theorem turnReverse (b : Bool) (x : ℂ) : turn (!b) x = -(turn b x) := by
  cases b <;> simp [turn]

def evaluate {G : Type*} [AddCommGroup G] (r : Four → ℤ) (x : Four → G) :=
  ∑ i, r i • x i

theorem evaluate_add {G : Type*} [AddCommGroup G] (r : Four → ℤ) (x y : Four → G) :
    evaluate r (x+y) = evaluate r x+evaluate r y := by
  simp [evaluate,smul_add,sum_add_distrib]

theorem evaluate_mul {G : Type*} [AddCommGroup G] (A B : Rows)
    (x : Four → G) (i : Four) :
    evaluate (A i) (fun j => evaluate (B j) x) = evaluate ((A*B) i) x := by
  simp only [evaluate,smul_sum,smul_smul,Matrix.mul_apply,sum_smul]
  rw [sum_comm]

def signedSum (s : Vertex) (f : active s → ℂ) := ∑ i, turn (signed s i) (f i)

def charge (j : Bool) (s : Vertex) (x : Four → Input) :=
  signedSum s (fun i => phase j (evaluate (basis s (KSOuter.take s i)) x))

def common (j : Bool) (x : Four → Input) := phase j (x 0)+phase j (x 1)-phase j (x 2)-phase j (x 3)

def table (j : Bool) (x : Four → Input) : Vertex → ℂ :=
  ![common j x,
    -(phase j (x 0-x 2-x 3)) + -(phase j (x 1-x 2+x 3)) +
      phase j (x 0+x 1-x 2) + phase j (x 0-x 1-x 3),
    phase j (x 0)-phase j (x 2),phase j (x 0)-phase j (x 3),
    phase j (x 1)-phase j (x 2),phase j (x 1)-phase j (x 3),0,0]

set_option maxHeartbeats 1800000 in
theorem chart (j : Bool) (s : Vertex) (x : Four → Input) :
    charge j s x = table j x s := by
  fin_cases s
  · have h : charge j 0 x = phase j (evaluate ![1,0,0,0] x) + phase j (evaluate ![0,1,0,0] x) + -(phase j (evaluate ![0,0,1,0] x)) + -(phase j (evaluate ![0,0,0,1] x)) := by
      exact Fin.sum_univ_four (fun i : Fin 4 => turn (signed 0 i)
        (phase j (evaluate (basis 0 (KSOuter.take 0 i)) x)))
    change charge j 0 x = table j x 0
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · have h : charge j 1 x = -(phase j (evaluate ![1,0,-1,-1] x)) + -(phase j (evaluate ![0,1,-1,1] x)) + phase j (evaluate ![1,1,-1,0] x) + phase j (evaluate ![1,-1,0,-1] x) := by
      exact Fin.sum_univ_four (fun i : Fin 4 => turn (signed 1 i)
        (phase j (evaluate (basis 1 (KSOuter.take 1 i)) x)))
    change charge j 1 x = table j x 1
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · have h : charge j 2 x = phase j (evaluate ![1,0,0,0] x) + -(phase j (evaluate ![0,0,1,0] x)) := by
      exact Fin.sum_univ_two (fun i : Fin 2 => turn (signed 2 i)
        (phase j (evaluate (basis 2 (KSOuter.take 2 i)) x)))
    change charge j 2 x = table j x 2
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · have h : charge j 3 x = phase j (evaluate ![1,0,0,0] x) + -(phase j (evaluate ![0,0,0,1] x)) := by
      exact Fin.sum_univ_two (fun i : Fin 2 => turn (signed 3 i)
        (phase j (evaluate (basis 3 (KSOuter.take 3 i)) x)))
    change charge j 3 x = table j x 3
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · have h : charge j 4 x = phase j (evaluate ![0,1,0,0] x) + -(phase j (evaluate ![0,0,1,0] x)) := by
      exact Fin.sum_univ_two (fun i : Fin 2 => turn (signed 4 i)
        (phase j (evaluate (basis 4 (KSOuter.take 4 i)) x)))
    change charge j 4 x = table j x 4
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · have h : charge j 5 x = phase j (evaluate ![0,1,0,0] x) + -(phase j (evaluate ![0,0,0,1] x)) := by
      exact Fin.sum_univ_two (fun i : Fin 2 => turn (signed 5 i)
        (phase j (evaluate (basis 5 (KSOuter.take 5 i)) x)))
    change charge j 5 x = table j x 5
    rw [h]
    simp [table,common,evaluate,Fin.sum_univ_four,sub_eq_add_neg]
  · change (∑ i : Fin 0, turn (signed 6 i) (phase j (evaluate (basis 6 (KSOuter.take 6 i)) x))) = (0:ℂ)
    exact Finset.sum_of_isEmpty _
  · change (∑ i : Fin 0, turn (signed 7 i) (phase j (evaluate (basis 7 (KSOuter.take 7 i)) x))) = (0:ℂ)
    exact Finset.sum_of_isEmpty _

def restricted (s : Vertex) (x : Four → Input) :=
  ∀ i : Four, 4-level s ≤ i.val → evaluate (basis s i) x = 0

end
end KSVeil