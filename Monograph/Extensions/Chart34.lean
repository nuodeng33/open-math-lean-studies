module

public import MatrixCertificates.MultiplicationRank32Membership
import all MatrixCertificates.MultiplicationRank32Coefficients

/-! The earlier 34-weight chart belongs to the full 35-weight
product-20 family, after exchanging the factors at gates 4, 5 and 6. -/
@[expose] public section
namespace MultiplicationBudget.Chart

open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

noncomputable section

def embed34 {R : Type*} [Zero R] (p : Fin 34 → R) : Fin 35 → R :=
  ![p 0,0,p 1,p 2,p 3,p 4,p 8,p 9,p 5,p 6,p 7,p 14,p 15,p 16,p 10,p 11,p 12,p 13,
    p 22,p 23,p 24,p 25,p 17,p 18,p 19,p 20,p 21,p 26,p 27,p 28,p 29,p 30,p 31,p 32,p 33]

theorem embedded_circuit {R : Type*} [CommSemiring R] (p : Fin 34 → R) (x : R) :
    circuit p x = Rank32.wire .product20 (embed34 p) x := by
  let a := x*x
  let b := (a+p 0*x)*a
  let c := (b+p 1*x+p 2*a)*(b+p 3*x+p 4*a)
  let d := (b+p 8*x+p 9*a)*(c+p 5*x+p 6*a+p 7*b)
  let e := (c+p 14*x+p 15*a+p 16*b)*(d+p 10*x+p 11*a+p 12*b+p 13*c)
  have hz : a+embed34 p 1*x = a := by
    change a+0*x = a
    rw [zero_mul,add_zero]
  unfold circuit Rank32.wire
  dsimp only
  rw [hz,mul_comm (c+p 5*x+p 6*a+p 7*b) (b+p 8*x+p 9*a),
    mul_comm (d+p 10*x+p 11*a+p 12*b+p 13*c) (c+p 14*x+p 15*a+p 16*b),
    mul_comm (e+p 17*x+p 18*a+p 19*b+p 20*c+p 21*d) (d+p 22*x+p 23*a+p 24*b+p 25*c)]
  rfl

def param34 (v : R33) (i : Fin 34) : ℝ := (pGerm i).f v
def poly34 (v : R33) : ℝ[X] := Rank32.wire .product20 (fun j => C (embed34 (param34 v) j)) X

theorem poly34_computed (v : R33) :
    Computes (inputs ℝ) 6 (poly34 v) ∧ (poly34 v).natDegree ≤ 32 :=
  ⟨Rank32.wire_computes _ _,Rank32.wire_degree _ _⟩

theorem sample34_eval (v : R33) (i : Fin 33) :
    sampleMap v i = (poly34 v).eval (i.val:ℝ) := by
  have h := circuit_map (fun g : Germ => g.f v)
    (fun _ _ => rfl) (fun _ _ => rfl) pGerm (cst i.val)
  have he := Rank32.wire_map .product20 (Polynomial.eval (i.val:ℝ))
    (fun _ _ => Polynomial.eval_add) (fun _ _ => Polynomial.eval_mul)
    (fun j => C (embed34 (param34 v) j)) X
  change (circuit pGerm (cst i.val)).f v = _
  rw [h]
  change circuit (param34 v) (i.val:ℝ) = _
  rw [embedded_circuit]
  simpa only [poly34,Function.comp_def,eval_C,eval_X] using he.symm

def coeff34 (v : R33) (i : Fin 33) := (poly34 v).coeff i.val

theorem grid34 (v : R33) : Matrix.vandermonde (fun i : Fin 33 => (i.val:ℝ)) *ᵥ coeff34 v = sampleMap v := by
  funext i
  rw [sample34_eval,Polynomial.eval_eq_sum_range' ((poly34_computed v).2.trans_lt
    (by decide : 32 < 33))]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(poly34 v).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (i.val:ℝ)^j*(poly34 v).coeff j) 33]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

end
end MultiplicationBudget.Chart
