module

public import RankCompetition.NR01.TransferLinearSplit

/-! Taking two adjacent rows and two adjacent columns in every
minor reproduces the slack matrix with its two indices exchanged.
The induced product on ordered label pairs may have signed entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {I : Type*} {n r : ℕ}

def minor (a b : I → ℝ) (k l : I) := a k*b l - b k*a l

lemma skew (a b : I → ℝ) (k l) : minor a b k l = -minor a b l k := by
  unfold minor
  ring

lemma expand [Fintype I] (a b c d : I → ℝ) :
    ∑ k, ∑ l, minor a b k l * minor c d k l =
      2 * ((∑ k, a k*c k)*(∑ l, b l*d l) - (∑ k, a k*d k)*(∑ l, b l*c l)) := by
  have h (k l : I) :
      minor a b k l * minor c d k l =
        (a k*c k)*(b l*d l) - (a k*d k)*(b l*c l) -
        (b k*c k)*(a l*d l) + (b k*d k)*(a l*c l) := by
    unfold minor
    ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
  ring

lemma turn_after (i j : Fin n) :
    turn i j (after j) = slack n (before j) (after j) * slack n j i := by
  rw [turn_rotate,turn,slack_right,zero_mul,sub_zero]

def angularMass (n : ℕ) := 4 * sin (2*theta n)*sin (theta n)

lemma angular_pos (hn : 3 ≤ n) : 0 < angularMass n :=
  mul_pos (mul_pos (by norm_num) (sin_step hn)) (Odd.Gon.sin_pos hn)

lemma angular_eq (j : Fin n) : 2*slack n (before j) (after j) = angularMass n := by
  have hh : slack n (before j) (after j) - slack n j (after j) =
      2*sin (Odd.Gon.ray (after j)-Odd.Gon.ray j)*sin (theta n) := by
    rw [(incident_angles j (after j)).1,(incident_angles j (after j)).2,cos_add,
      cos_sub (Odd.Gon.ray (after j)-Odd.Gon.ray j) (theta n)]
    ring
  rw [slack_right,sub_zero,sin_after,sub_self,zero_add] at hh
  rw [hh,angularMass]
  ring

def left (u : Fin n → Fin r → ℝ) (i : Fin n) (k l : Fin r) :=
  minor (u (before i)) (u i) k l

def right (v : Fin r → Fin n → ℝ) (j : Fin n) (k l : Fin r) :=
  minor (fun t => v t j) (fun t => v t (after j)) k l

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

lemma ordered (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (i y z : Fin n) :
    ∑ k, ∑ l, left u i k l * minor (fun t => v t y) (fun t => v t z) k l =
      2 * turn i y z := by
  rw [turn,mul_comm (slack n i y),he,he,he,he]
  exact expand (u (before i)) (u i) (fun t => v t y) (fun t => v t z)

theorem reproduce (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (i j : Fin n) :
    ∑ k, ∑ l, left u i k l * right v j k l = angularMass n * slack n j i := by
  unfold right
  rw [ordered he,turn_after,← mul_assoc,angular_eq]

end RankCompetition.NR01.Transfer.Wedge
