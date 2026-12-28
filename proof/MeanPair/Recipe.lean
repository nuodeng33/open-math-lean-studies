module

public import MeanPair.FirstLift

/-! MEAN-PAIR. Reconstruction of the prefix from the two outputs, on the indicated open set. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
noncomputable section

structure Recipe where
  u : ℝ
  v : ℝ
  w : ℝ
  d : ℝ
  e : ℝ
  z : ℝ

def pivot (D r : ℝ[X]) (a b : ℝ) :=
  r.coeff 7-(D.coeff 10-a)*r.coeff 9-(D.coeff 9-b)*r.coeff 10

def recover (D r : ℝ[X]) (a b : ℝ) : Recipe :=
  let z := 2*r.coeff 10*r.coeff 9/pivot D r a b
  let u := D.coeff 10-a+r.coeff 10/z
  let v := D.coeff 9-b+r.coeff 9/z
  let d := D.coeff 10-u
  let e := D.coeff 9-v
  ⟨u,v,D.coeff 7-u*e-v*d,d,e,z⟩

def Recipe.oct (x : Recipe) := stem x.u x.v x.w

def OpenRows (D r : ℝ[X]) (a b : ℝ) :=
  r.coeff 10 ≠ 0 ∧ r.coeff 9 ≠ 0 ∧ pivot D r a b ≠ 0

def Guard (D r : ℝ[X]) (a b : ℝ) :=
  let t := recover D r a b
  OpenRows D r a b ∧ residue t.oct t.d t.e ≠ 0 ∧ residue t.oct a b ≠ 0

structure Recipe.Fits (x : Recipe) (D r : ℝ[X]) (a b : ℝ) : Prop where
  ten : D.coeff 10 = x.u+x.d
  nine : D.coeff 9 = x.v+x.e
  seven : D.coeff 7 = x.w+x.u*x.e+x.v*x.d
  rten : r.coeff 10 = x.z*(x.u+a-D.coeff 10)
  rnine : r.coeff 9 = x.z*(x.v+b-D.coeff 9)
  rseven : r.coeff 7 = x.u*r.coeff 9+x.v*r.coeff 10

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma recover_fits (h : OpenRows D r a b) : (recover D r a b).Fits D r a b := by
  let z := 2*r.coeff 10*r.coeff 9/pivot D r a b
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.1) h.2.1) h.2.2
  have hz' : z * pivot D r a b = 2*r.coeff 10*r.coeff 9 := div_mul_cancel₀ _ h.2.2
  have h₁ := mul_div_cancel₀ (r.coeff 10) hz
  have h₂ := mul_div_cancel₀ (r.coeff 9) hz
  constructor
  · dsimp only [recover];ring
  · dsimp only [recover];ring
  · dsimp only [recover];ring
  · dsimp only [recover];change _ = z*(_-a+_ / z+a-_)
    linear_combination -h₁
  · dsimp only [recover];change _ = z*(_-b+_ / z+b-_)
    linear_combination -h₂
  · change r.coeff 7 =
      (D.coeff 10-a+r.coeff 10/z)*r.coeff 9+(D.coeff 9-b+r.coeff 9/z)*r.coeff 10
    apply mul_left_cancel₀ hz
    unfold pivot at hz'
    linear_combination hz' - r.coeff 9*h₁ - r.coeff 10*h₂

end
end MultiplicationBudget.MeanPair
