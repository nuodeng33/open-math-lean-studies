module

public import OrderedB.Gates
public import MatrixCertificates.MultiplicationRank32Open

/-! The original ordered thirty-three-parameter map as a six-product wire. The two twelfth-degree factors are assigned different input positions. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32 Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev Slots (R : Type*) := Fin 33 → R

def coefficients {R : Type*} [Add R] (w : Slots R) (zero one : R) : Fin 35 → R :=
  ![w 0,zero,w 2,w 1 + one,w 3,w 1,w 7,w 8,w 4,w 5,w 6,
    w 13,w 14,w 15,w 9,w 10,w 11,w 12,w 21,w 22,w 23,w 24,
    w 16,w 17,w 18,w 19,w 20,w 25,w 26,w 27,w 28,w 29,w 30,w 31,w 32]

def program {R : Type*} [One R] [Add R] [Mul R] (w : Slots R) (zero one x : R) :=
  wire .product20 (coefficients w zero one) x

lemma program_map {R S : Type*} [One R] [Add R] [Mul R] [One S] [Add S] [Mul S]
    (f : R → S) (ha : ∀ a b, f (a+b) = f a + f b) (hm : ∀ a b, f (a*b) = f a * f b)
    (w : Slots R) (zero one x : R) :
    f (program w zero one x) = program (f ∘ w) (f zero) (f one) (f x) := by
  rw [program,wire_map _ f ha hm,program]
  have hw : f ∘ coefficients w zero one = coefficients (f ∘ w) (f zero) (f one) := by
    funext i
    fin_cases i <;> first | rfl | exact ha _ _
  rw [hw]

variable {R : Type*}

def raw [CommRing R] (w : Slots R) : R[X] := program (C ∘ w) 0 1 X

theorem raw_wire [CommRing R] (w : Slots R) :
    raw w = wire .product20 (fun i => C (coefficients w 0 1 i)) X := by
  have he : coefficients (C ∘ w) 0 1 = fun i => C (coefficients w 0 1 i) := by
    funext i
    fin_cases i <;> first | rfl | exact (map_zero C).symm |
      exact (show C (w 1) + 1 = C (w 1 + 1) by rw [map_add,map_one])
  rw [raw,program,he]

theorem raw_budget (w : Slots ℝ) : Computes (inputs ℝ) 6 (raw w) ∧ (raw w).natDegree ≤ 32 := by
  rw [raw_wire]
  exact ⟨wire_computes _ _,wire_degree _ _⟩

def assemble [Zero R] [One R] (z : Rest R) (u v : R) : Slots R :=
  ![0,z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,v,u,z 8,z 9,z 10,z 11,z 12,z 13,z 14,
    z 15,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,1]

end
end MultiplicationBudget.OrderedB
