import SixthBranchRows
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Compute a homogeneous part of a packed table without evaluating a
monic division. This applies to the two boundary tests. -/
namespace MF25.ReflectionSixthPacket.Lift.Grade
open RatJet MultiplicationBudget.BReflection.TransferBase64 Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000
variable {A : Type} [CommRing A] [Algebra ℚ A]

def mass (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,i,k => w i*(k%64)+mass w n (i+1) (k/64)

def up (w : ℕ → ℕ) (x : ℕ → A) := fun j => X^(w j)*C (x j)

omit [Algebra ℚ A] in
theorem key (w : ℕ → ℕ) (x : ℕ → A) : ∀ n j k,
    evalMKey (up w x) n j k=C (evalMKey x n j k)*X^(mass w n j k)
  | 0,_,_ => by rw [evalMKey,evalMKey,mass,pow_zero,map_one,mul_one]
  | n+1,j,k => by
    rw [evalMKey,evalMKey,up,mul_pow,key w x n _ _,mass,pow_add,←pow_mul,map_mul,map_pow]
    ring

def pick (w : ℕ → ℕ) (g : ℕ) (p : RP) := p.filter fun m => mass w 42 0 m.1 == g

theorem picked (w : ℕ → ℕ) (g : ℕ) (x : ℕ → A) : ∀ p : RP,
    (evalR 42 (up w x) p).coeff g=evalR 42 x (pick w g p)
  | [] => by rw [evalR,coeff_zero];rfl
  | (j,c)::p => by
    rw [evalR,coeff_add,picked w g x p,key,←C.map_rat_algebraMap,
      ←mul_assoc,←map_mul,coeff_C_mul_X_pow]
    by_cases h : mass w 42 0 j=g
    · rw [ite_eq_left h.symm]
      simp [pick,h,evalR]
    · rw [ite_eq_right (Ne.symm h),zero_add]
      simp [pick,h]

def passive : ℕ → ℕ := pack (fun _ => 1) 0

theorem passive_zero (b : ℕ → A) (x : Column A) (p : RP) :
    evalR 42 (pack b x) (pick passive 0 p)=evalR 42 (pack 0 x) p := by
  let f := Polynomial.evalRingHom (0:A)
  let g : A[X] →ₐ[ℚ] A := {f with commutes' := f.map_rat_algebraMap}
  have e : g ∘ up passive (pack b x)=pack 0 x := by
    funext i
    change Polynomial.eval 0 (X^passive i*C (pack b x i))=_
    by_cases hi : i<10
    · simp [passive,pack,hi]
    by_cases he : i=13
    · simp [passive,pack,he]
    · simp [passive,pack,hi,he]
  rw [←picked,coeff_zero_eq_eval_zero]
  exact (evalR_naturality 42 g _ p).trans (by rw [e])

#print axioms key
#print axioms picked
#print axioms passive_zero
end
end MF25.ReflectionSixthPacket.Lift.Grade
