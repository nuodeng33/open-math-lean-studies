module

public import RankCompetition.NR01.ShadowGridGap

/-!
# Converting a side-pencil identity to the angular equation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Real

private def turn (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

private theorem turn_add (t u : ℝ) : turn t * turn u = turn (t+u) := by
  rw [turn,turn,turn,← Complex.exp_add,Complex.ofReal_add,add_mul]

private theorem turn_opposites (t u x y : ℝ) (h : x = t-u) (h' : y = t+u) :
    turn x + turn y = 2 * turn t * (cos u : ℂ) := by
  rw [h,h',sub_eq_add_neg,← turn_add,← turn_add]
  have he : turn (-u) + turn u = 2*(cos u : ℂ) := by
    rw [turn,turn,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg]
    ring
  linear_combination turn t * he

private theorem cosine_of_identity (t m q : ℝ)
    (h : (1+turn (2*t)) * ((turn (2*t))^2 * turn ((1-q)*(2*t)) +
      turn (2*t) * turn (m*(2*t))) =
      turn (2*t) * (1+turn (m*(2*t))) * ((turn (2*t))^2 + turn ((1-q)*(2*t)))) :
    cos t * cos ((m+q-2)*t) = cos (m*t)*cos ((q+1)*t) := by
  have h0 : turn 0 = 1 := by simp [turn]
  have h1 := turn_opposites t t 0 (2*t) (by ring) (by ring)
  have h2 := turn_opposites ((4+m-q)*t) ((m+q-2)*t)
    ((2*t+2*t)+(1-q)*(2*t)) (2*t+m*(2*t)) (by ring) (by ring)
  have h3 := turn_opposites (m*t) (m*t) 0 (m*(2*t)) (by ring) (by ring)
  have h4 := turn_opposites ((3-q)*t) ((q+1)*t) ((1-q)*(2*t)) (2*t+2*t) (by ring) (by ring)
  rw [h0] at h1 h3
  rw [pow_two,turn_add,turn_add,turn_add (2*t) (m*(2*t)),add_comm (turn (2*t+2*t)),
    h1,h2,h3,h4] at h
  have he : turn t * turn ((4+m-q)*t) = turn (2*t) * turn (m*t) * turn ((3-q)*t) := by
    rw [turn_add,turn_add,turn_add]
    congr 1
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  apply mul_left_cancel₀ (show 4 * (turn t * turn ((4+m-q)*t)) ≠ 0 from
    mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
  linear_combination h - 4 * (cos (m*t) : ℂ) * (cos ((q+1)*t) : ℂ) * he

private theorem gap_equation (t m q : ℝ)
    (h : cos t * cos ((m+q-2)*t) = cos (m*t)*cos ((q+1)*t)) :
    gap t ((m-2)*t) ((q-1)*t) = 0 := by
  have he := congrArg (fun x => 2*x) h
  change 2*(cos t * cos ((m+q-2)*t)) = 2*(cos (m*t) * cos ((q+1)*t)) at he
  rw [← mul_assoc,← mul_assoc,two_mul_cos_mul_cos,two_mul_cos_mul_cos] at he
  rw [← cos_neg (t - _),
    show -(t-(m+q-2)*t) = (m-2)*t+(q-1)*t by ring,
    show t+(m+q-2)*t = ((m-2)*t+(q-1)*t+3*t)-t by ring,
    show m*t-(q+1)*t = (m-2)*t-(q-1)*t by ring,
    show m*t+(q+1)*t = ((m-2)*t+(q-1)*t+3*t)+t by ring] at he
  unfold gap
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_sub,← mul_assoc,← mul_assoc,two_mul_sin_mul_sin,two_mul_sin_mul_sin,
    ← cos_neg (t - _),neg_sub,add_comm t ((m-2)*t+(q-1)*t+3*t)]
  linarith

variable [NeZero n]

private theorem relative_root (i j : Fin n) :
    root i = root j * turn (((i-j).val : ℝ) * (2*theta n)) := by
  have ht : turn (((i-j).val : ℝ) * (2*theta n)) = root (i-j) := by
    unfold turn root ray
    congr 3
    ring
  rw [ht,← add_root,add_sub_cancel]

private theorem reflected_root (i j : Fin n) :
    root i = root j * turn ((1-(((j-i).val : ℝ)+1)) * (2*theta n)) := by
  have he := relative_root j i
  conv_rhs => rw [he,mul_assoc,turn_add]
  rw [show ((j-i).val:ℝ) * (2*theta n) +
    (1-(((j-i).val:ℝ)+1)) * (2*theta n) = 0 by ring]
  simp [turn]

theorem terminal_equation (hn : 35 ≤ n) {a b y : Fin n} (hm : 4 ≤ (b-a).val)
    (h2 : 2*(b-a).val < n) (hq : 2 ≤ (a-y).val+1)
    (h3 : (b-a).val + ((a-y).val+1) < n)
    (h : chordDet (root a) (spin n * root a) (root b) (spin n * root b)
      (root (a+1+1)) (root y) = 0) : False := by
  have he : b ≠ a := by
    intro e
    rw [e,sub_self,Fin.val_zero] at hm
    omega
  have hu := equation ((root_inj n).ne he) h
  let t := theta n
  let m := ((b-a).val:ℝ)
  let q := ((a-y).val:ℝ)+1
  have hz : turn (2*t) = spin n := by
    unfold turn spin t theta
    push_cast
    congr 1
    ring
  have hy : root y = root a * turn ((1-q)*(2*t)) := reflected_root y a
  have hb : root b = root a * turn (m*(2*t)) := relative_root b a
  rw [step,step,hy,hb,← hz] at hu
  apply no_long_pair hn hm h2 hq h3
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add]
  push_cast
  apply gap_equation t m q
  apply cosine_of_identity
  apply mul_left_cancel₀ (pow_ne_zero 2 (nz a))
  linear_combination hu

end RankCompetition.NR01.Odd.Cubic
