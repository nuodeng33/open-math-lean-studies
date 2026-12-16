import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # MAIS-O92, issue 68: the physical softplus loss
Use additive notation for a finite group; commutativity is not required.
Parameter block 0 is u, block 1 is v, and block 2 is w. -/

open Real Filter Topology

namespace O92
noncomputable section

abbrev Param (G : Type*) := EuclideanSpace ℝ (Fin 3 × G)

def soft (β s : ℝ) := log (1 + exp (β*s)) / β

def logistic (β s : ℝ) := exp (β*s) / (1 + exp (β*s))

theorem soft_pos {β : ℝ} (hb : 0 < β) (s : ℝ) : 0 < soft β s :=
  div_pos (log_pos (lt_add_of_pos_right _ (exp_pos _))) hb

theorem soft_deriv {β : ℝ} (hb : 0 < β) (s : ℝ) :
    HasDerivAt (soft β) (logistic β s) s := by
  have e : HasDerivAt (fun t => exp (β*t)) (exp (β*s) * β) s := by
    simpa using ((hasDerivAt_id' s).const_mul β).exp
  have h := ((e.const_add 1).log (by positivity)).div_const β
  convert h using 1
  unfold logistic
  field_simp

theorem logistic_strict {β : ℝ} (hb : 0 < β) : StrictMono (logistic β) := by
  intro a b hab
  unfold logistic
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hb)]

variable {G : Type*} [Fintype G] [AddGroup G]

def gate (β : ℝ) (p : Param G) (a b : G) := soft β (p (0,a) + p (1,b))
def normalizer (β : ℝ) (p : Param G) (a b : G) :=
  ∑ c, exp (gate β p a b * p (2,c))
def pred (β : ℝ) (p : Param G) (a b c : G) :=
  exp (gate β p a b * p (2,c)) / normalizer β p a b

def Uniform (β : ℝ) (p : Param G) :=
  ∀ a b c d : G, pred β p a b c = pred β p a b d

def ConstOut (p : Param G) := ∀ c d : G, p (2,c) = p (2,d)

def cost (β : ℝ) (p : Param G) (a b : G) :=
  log (normalizer β p a b) - gate β p a b * p (2,a+b)

def loss (β : ℝ) (p : Param G) : ℝ :=
  (∑ a, ∑ b, cost β p a b) / (Fintype.card G : ℝ)^2

theorem nz (β : ℝ) (p : Param G) (a b : G) : 0 < normalizer β p a b :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem cross_entropy (β : ℝ) (p : Param G) :
    loss β p = (∑ a, ∑ b, -log (pred β p a b (a+b))) / (Fintype.card G : ℝ)^2 := by
  unfold loss
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pred, log_div (exp_pos _).ne' (nz β p a b).ne', log_exp, neg_sub, cost]

theorem uniform_iff {β : ℝ} (hb : 0 < β) (p : Param G) :
    Uniform β p ↔ ConstOut p := by
  constructor
  · intro h c d
    have h' := (div_left_inj' (nz β p 0 0).ne').mp (h 0 0 c d)
    exact mul_left_cancel₀ (soft_pos hb _).ne' (exp_injective h')
  · intro h a b c d
    unfold pred
    rw [h c d]

theorem flat_cost (β : ℝ) {p : Param G} (h : ConstOut p) (a b : G) :
    cost β p a b = log (Fintype.card G : ℝ) := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have he : normalizer β p a b = Fintype.card G * exp (gate β p a b * p (2,a+b)) := by
    unfold normalizer
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i _ => by rw [h i (a+b)])
  rw [cost, he, log_mul hc (exp_pos _).ne', log_exp, add_sub_cancel_right]

theorem flat_loss (β : ℝ) {p : Param G} (h : ConstOut p) :
    loss β p = log (Fintype.card G : ℝ) := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [loss, flat_cost β h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem smooth (β : ℝ) : ContDiff ℝ 2 (loss (G:=G) β) := by
  have gate_smooth (a b : G) : ContDiff ℝ 2 (fun p : Param G => gate β p a b) := by
    unfold gate soft
    have a' : ContDiff ℝ 2 (fun p : Param G => p (0,a)) :=
      (EuclideanSpace.proj (ι:=Fin 3 × G) (𝕜:=ℝ) (0,a)).contDiff
    have b' : ContDiff ℝ 2 (fun p : Param G => p (1,b)) :=
      (EuclideanSpace.proj (ι:=Fin 3 × G) (𝕜:=ℝ) (1,b)).contDiff
    exact ((contDiff_const.add (contDiff_const.mul (a'.add b')).exp).log
      fun p => by positivity).div_const β
  have out_smooth (c : G) : ContDiff ℝ 2 (fun p : Param G => p (2,c)) :=
    (EuclideanSpace.proj (ι:=Fin 3 × G) (𝕜:=ℝ) (2,c)).contDiff
  have c_smooth (a b : G) : ContDiff ℝ 2 (fun p : Param G => cost β p a b) := by
    have n_smooth : ContDiff ℝ 2 (fun p : Param G => normalizer β p a b) := by
      exact ContDiff.sum fun c _ => ((gate_smooth a b).mul (out_smooth c)).exp
    exact (n_smooth.log fun p => (nz β p a b).ne').sub
      ((gate_smooth a b).mul (out_smooth (a+b)))
  exact (ContDiff.sum fun a _ => ContDiff.sum fun b _ => c_smooth a b).div_const _

end
end O92

#print axioms O92.cross_entropy
#print axioms O92.uniform_iff
#print axioms O92.smooth
