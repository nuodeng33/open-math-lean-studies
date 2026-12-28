module

public import OrderedB.Centered

/-! The unquotiented gate order from synthesis/inputs/five-d/verify.py lines 92–108. On the centered monic slice, u and v are the original slots 10 and 9. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R]

abbrev Rest (R : Type*) := Fin 29 → R

def lin2 (x y : R) : R[X] := C x * X + C y * X^2
def lin4 (x y a : R) : R[X] := lin2 x y + C a * X^4

def oct (z : Rest R) : R[X] :=
  (X^4 + lin2 (z 1) (z 0 + 1)) * (X^4 + lin2 (z 2) (z 0))

def tw (z : Rest R) : R[X] :=
  (oct z + lin4 (z 3) (z 4) (z 5)) * (X^4 + lin2 (z 6) (z 7))

def mix8 (z : Rest R) (x y a b : R) : R[X] := lin4 x y a + C b * oct z

def J (z : Rest R) := oct z + lin4 (z 10) (z 11) (z 12)

def twenty (z : Rest R) (u v : R) := (tw z + mix8 z v u (z 8) (z 9)) * J z

def rightFactor (z : Rest R) := tw z + mix8 z (z 18) (z 19) (z 20) (z 21)

def D (z : Rest R) := rightFactor z + C (z 28)

def addend (z : Rest R) := mix8 z (z 13) (z 14) (z 15) (z 16) + C (z 17) * tw z

def last (z : Rest R) (u v : R) := (twenty z u v + addend z) * rightFactor z

def low (z : Rest R) :=
  C (z 22) + mix8 z (z 23) (z 24) (z 25) (z 26) + C (z 27) * tw z

def Y (z : Rest R) (u v : R) := last z u v + (low z + C (z 28) * twenty z u v)

def alpha (z : Rest R) := z 9 - z 21

def delta (z : Rest R) (s r : R) : R[X] := J z * lin2 r s

theorem shift (z : Rest R) (u v s r : R) :
    Y z (u+s) (v+r) = Y z u v + D z * delta z s r := by
  have e : twenty z (u+s) (v+r) = twenty z u v + delta z s r := by
    unfold twenty mix8 lin4 delta lin2
    rw [map_add,map_add]
    ring
  rw [Y,last,e,Y,last,D]
  ring

lemma bound2 (x y : R) : (lin2 x y).natDegree ≤ 2 := by unfold lin2; compute_degree!

lemma bound4 (x y a : R) : (lin4 x y a).natDegree ≤ 4 := by unfold lin4 lin2; compute_degree!

variable [Nontrivial R]

lemma oct_top (z : Rest R) : Centered (oct z) 8 :=
  (centered_X_four.add (by have h := bound2 (z 1) (z 0+1); omega)).mul
    (centered_X_four.add (by have h := bound2 (z 2) (z 0); omega))

lemma tw_top (z : Rest R) : Centered (tw z) 12 :=
  ((oct_top z).add (by have h := bound4 (z 3) (z 4) (z 5); omega)).mul
    (centered_X_four.add (by have h := bound2 (z 6) (z 7); omega))

lemma J_top (z : Rest R) : Centered (J z) 8 :=
  (oct_top z).add (by have h := bound4 (z 10) (z 11) (z 12); omega)

lemma mix_bound (z : Rest R) (x y a b : R) : (mix8 z x y a b).natDegree ≤ 8 := by
  unfold mix8
  exact natDegree_add_le_of_degree_le (le_trans (bound4 _ _ _) (by decide))
    ((natDegree_C_mul_le _ _).trans (oct_top z).degree.le)

lemma right_top (z : Rest R) : Centered (rightFactor z) 12 :=
  (tw_top z).add (by have h := mix_bound z (z 18) (z 19) (z 20) (z 21); omega)

lemma D_top (z : Rest R) : Centered (D z) 12 :=
  (right_top z).add (by rw [natDegree_C]; decide)

lemma twenty_top (z : Rest R) (u v : R) : Centered (twenty z u v) 20 :=
  ((tw_top z).add (by have h := mix_bound z v u (z 8) (z 9); omega)).mul (J_top z)

lemma addend_le (z : Rest R) : (addend z).natDegree ≤ 12 := by
  unfold addend
  exact natDegree_add_le_of_degree_le ((mix_bound _ _ _ _ _).trans (by decide))
    ((natDegree_C_mul_le _ _).trans (tw_top z).degree.le)

lemma low_le (z : Rest R) : (low z).natDegree ≤ 12 := by
  unfold low
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by simp)
    ((mix_bound _ _ _ _ _).trans (by decide))) ((natDegree_C_mul_le _ _).trans (tw_top z).degree.le)

theorem Y_top (z : Rest R) (u v : R) : Centered (Y z u v) 32 := by
  have h₁ : Centered (last z u v) 32 :=
    ((twenty_top z u v).add (by have h := addend_le z; omega)).mul (right_top z)
  apply h₁.add
  have he : (low z + C (z 28) * twenty z u v).natDegree ≤ 20 :=
    natDegree_add_le_of_degree_le ((low_le z).trans (by decide))
      ((natDegree_C_mul_le _ _).trans (twenty_top z u v).degree.le)
  omega

end
end MultiplicationBudget.OrderedB
