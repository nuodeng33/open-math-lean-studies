module

public import LogRank.CurveTransport

/-! Mixing translates each zero-mean coefficient to the next
degree, preserving the total energy over the finite family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {I : Type} [Fintype I] {w : I → ℝ} {G : I → Curve r}

variable {P Q : I → Vec r}

theorem square_avg (hw : Paths.Mass w) (f : I → ℝ) (x : ℝ) :
    avg w (fun i => (x + (f i - avg w f))^2) =
    x^2 + (avg w (fun i => (f i)^2) - (avg w f)^2) := by
  have he (i : I) : w i*(x+(f i-avg w f))^2 =
      w i*(x-avg w f)^2 + (w i*f i)*(2*(x-avg w f)) + w i*(f i)^2 := by ring
  change ∑ i, w i*(x+(f i-avg w f))^2 = _
  simp only [he,sum_add_distrib,← sum_mul,hw.2]
  unfold avg
  ring

theorem turn_square (hw : Paths.Mass w) (G : I → Curve r) (j : Fin r) (n : ℕ) :
    avg w (fun i => (coord (turn w G i) (n+1) j)^2) =
      (coord (blend w G) (n+1) j)^2 + (avg w (fun i => (coord (G i) n j)^2)
        - (coord (blend w G) n j)^2) := by
  have he : coord (blend w G) n j = avg w (fun i => coord (G i) n j) :=
    congrFun (blend_coeff w G n) j
  simp only [advance,he]
  exact square_avg hw (fun i => coord (G i) n j) _

theorem turn_level (hw : Paths.Mass w) (G : I → Curve r) (n : ℕ) :
    avg w (fun i => level (turn w G i) (n+1)) =
      level (blend w G) (n+1) +
        (avg w (fun i => level (G i) n) - level (blend w G) n) := by
  unfold level avg
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset I)) (t := (univ : Finset (Fin r)))
    (f := fun i j => w i * coord (G i) n j ^ 2),← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => turn_square hw G j n)

theorem turn_start (hw : Paths.Mass w) (G : I → Curve r) :
    avg w (fun i => level (turn w G i) 0) = level (blend w G) 0 := by
  simp only [level,avg,start,← sum_mul,hw.2,one_mul]

theorem padding (g : Curve r) (hn : top g ≤ n) :
    (∑ j ∈ range (n+1), level g j) = energy g :=
  (energy_eq (Nat.lt_succ_iff.mpr hn)).symm

def total (G : I → Curve r) (w : I → ℝ) (n : ℕ) :=
  avg w fun i => ∑ j ∈ range (n+1), level (G i) j

theorem total_succ (G : I → Curve r) (w : I → ℝ) (n : ℕ) :
    total G w (n+1) = total G w n + avg w (fun i => level (G i) (n+1)) := by
  unfold total avg
  simp only [sum_range_succ,mul_add,sum_add_distrib]

theorem telescopes (hw : Paths.Mass w) (G : I → Curve r) (n : ℕ) :
    total (turn w G) w (n+1) = total G w n + level (blend w G) (n+1) := by
  induction n with
  | zero =>
    rw [total_succ,turn_level hw]
    have he (A : I → Curve r) : total A w 0 = avg w (fun i => level (A i) 0) := by
      simp [total]
    rw [he,he,turn_start hw]
    ring
  | succ n ih =>
    rw [total_succ,turn_level hw,ih,total_succ G]
    ring

theorem conserve (hw : Paths.Mass w) (G : I → Curve r) :
    avg w (fun i => energy (turn w G i)) = avg w (fun i => energy (G i)) := by
  let n := top (blend w G) + (univ.sup fun i => top (G i)) +
    (univ.sup fun i => top (turn w G i))
  have h₀ : top (blend w G) < n+1 := by unfold n;omega
  have h₁ (i) : top (G i) ≤ n := by
    have h := le_sup (s := univ) (f := fun i => top (G i)) (mem_univ i)
    unfold n;omega
  have h₂ (i) : top (turn w G i) ≤ n+1 := by
    have h := le_sup (s := univ) (f := fun i => top (turn w G i)) (mem_univ i)
    unfold n;omega
  have he := telescopes hw G n
  have hz : level (blend w G) (n+1) = 0 := by simp [level,high_zero h₀]
  simpa only [total,fun i => padding (G i) (h₁ i),fun i => padding (turn w G i) (h₂ i),
    hz,add_zero] using he

end LogRank.Saddle
