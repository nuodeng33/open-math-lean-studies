module

public import LogRank.CurvePotential

/-! The family of outgoing curves is obtained by mixing each
input with the weighted mean. The mixing probability is the
polynomial variable itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {I : Type} [Fintype I] {w : I → ℝ} {G : I → Curve r}

def avg (w : I → ℝ) (f : I → ℝ) := ∑ i, w i*f i

def center (w : I → ℝ) (P : I → Vec r) : Vec r := fun j => avg w (fun i => P i j)

def blend (w : I → ℝ) (G : I → Curve r) : Curve r := fun j => ∑ i, C (w i) * G i j

def turn (w : I → ℝ) (G : I → Curve r) (i : I) : Curve r :=
  fun j => blend w G j + X*(G i j - blend w G j)

theorem blend_coeff (w : I → ℝ) (G : I → Curve r) (n : ℕ) :
    coord (blend w G) n = center w (fun i => coord (G i) n) := by
  ext j
  simp only [coord,blend,center,avg,finsetSum_coeff,coeff_C_mul]

theorem start (w : I → ℝ) (G : I → Curve r) (i : I) :
    coord (turn w G i) 0 = coord (blend w G) 0 := by
  ext j
  simp [coord,turn]

theorem advance (w : I → ℝ) (G : I → Curve r) (i : I) (n : ℕ) (j : Fin r) :
    coord (turn w G i) (n+1) j = coord (blend w G) (n+1) j +
      (coord (G i) n j - coord (blend w G) n j) := by
  simp only [coord,turn,coeff_add,coeff_X_mul,coeff_sub]

theorem dot_center (w : I → ℝ) (P : I → Vec r) (q : Vec r) :
    dot (center w P) q = avg w (fun i => dot (P i) q) := by
  unfold dot center avg
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem dot_center_right (w : I → ℝ) (p : Vec r) (Q : I → Vec r) :
    dot p (center w Q) = avg w (fun i => dot p (Q i)) := by
  unfold dot center avg
  simp only [mul_sum,mul_left_comm (p _) (w _)]
  rw [sum_comm]

theorem abs_avg_le (hw : Paths.Mass w) {f : I → ℝ} (hf : ∀ i, |f i| ≤ b) :
    |avg w f| ≤ b := by
  have he : ∑ i, w i*b = b := by rw [← sum_mul,hw.2,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun i _ => ?_) he.le
  rw [abs_mul,abs_of_nonneg (hw.1 _)]
  exact mul_le_mul_of_nonneg_left (hf _) (hw.1 _)

theorem admissible {P : I → Vec r} (hw : Paths.Mass w) (ha : ∀ i, Accept L (P i) (G i))
    (i : I) : Accept L (center w P) (turn w G i) := by
  constructor
  · rw [start,blend_coeff]
    exact congrArg (center w) (funext (fun a => (ha a).1))
  intro a ht q hq
  have hc : atTime (blend w G) a = center w (fun i => atTime (G i) a) := by
    ext j
    simp only [atTime,blend,center,avg,eval_finsetSum,eval_mul,eval_C]
  have h₁ : |dot (atTime (blend w G) a) q| ≤ 1 := by
    rw [hc,dot_center]
    exact abs_avg_le hw fun j => (ha j).2 a ht _ hq
  have he : dot (atTime (turn w G i) a) q = (1-a)*dot (atTime (blend w G) a) q +
      a*dot (atTime (G i) a) q := by
    unfold dot
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [turn,atTime,eval_add,eval_mul,eval_X,eval_sub]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h₀ := ht.1
  have hm : 0 ≤ 1-a := by linarith [ht.2]
  rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg h₀]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hm)
    (mul_le_mul_of_nonneg_left ((ha i).2 a ht _ hq) h₀)).trans (by linarith)

end LogRank.Saddle
