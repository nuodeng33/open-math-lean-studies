module

public import RankCompetition.NR01.TransferWedge
public import RankCompetition.NR01.Support

/-! Agreement of two strict ratio comparisons witnesses every
positive slack. At an incidence each individual product of
minors vanishes, even if there are many unused coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {I : Type*} {n r : ℕ}

def agree (a b c d : I → ℝ) :=
  ∃ k l, 0 < minor a b k l ∧ 0 < minor c d k l

lemma agree_of_pos [Fintype I] {a b c d : I → ℝ}
    (h : 0 < ∑ k, ∑ l, minor a b k l * minor c d k l) : agree a b c d := by
  by_contra hh
  apply h.not_ge
  refine sum_nonpos fun k _ => sum_nonpos fun l _ => ?_
  by_contra! he
  rcases (mul_pos_iff.mp he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hh ⟨k,l,h₁,h₂⟩
  exact hh ⟨l,k,by rw [skew];exact neg_pos.mpr h₁,
    by rw [skew];exact neg_pos.mpr h₂⟩

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

theorem cyclic_agreement (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) {x y z}
    (ho : Around x y z) :
    agree (u (before x)) (u x) (fun t => v t y) (fun t => v t z) := by
  apply agree_of_pos
  change 0 < ∑ k, ∑ l, left u x k l * minor (fun t => v t y) (fun t => v t z) k l
  rw [ordered he]
  exact mul_pos (by norm_num) (ho.turn_pos hn)

lemma incident_edge {i j : Fin n} (h : incident j i) : i = j ∨ i = after j := by
  unfold incident at h
  unfold after
  split <;> simp only [Fin.ext_iff] <;> omega

lemma zero_atom (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (i j : Fin n) (hz : slack n i j = 0) (k : Fin r) : u i k * v k j = 0 := by
  rw [he] at hz
  exact (sum_eq_zero_iff_of_nonneg (s := univ) (fun _ _ =>
    mul_nonneg (hu _ _) (hv _ _))).mp hz _ (mem_univ k)

theorem incident_products (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) {i j}
    (hi : incident j i) (k l : Fin r) : left u i k l * right v j k l = 0 := by
  have hz (k : Fin r) := zero_atom hu hv he (before i) i
    (by simp [(incident_angles i i).1]) k
  have ht (k : Fin r) := zero_atom hu hv he i i
    (by simp [(incident_angles i i).2]) k
  unfold left right minor
  rcases incident_edge hi with h|h
  · subst j
    linear_combination u i l*v l (after i)*hz k - u (before i) l*v l (after i)*ht k -
      u (before i) k*v k (after i)*ht l + u i k*v k (after i)*hz l
  subst i
  linear_combination u (before (after j)) k*v k j*ht l - u (after j) k*v k j*hz l -
    u (after j) l*v l j*hz k + u (before (after j)) l*v l j*ht k

theorem agreement_iff (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) (i j : Fin n) :
    ¬incident j i ↔ ∃ k l, 0 < left u i k l ∧ 0 < right v j k l := by
  constructor
  · intro h
    have ht := mul_pos (angular_pos hn) (off_positive hn h)
    rw [← reproduce he] at ht
    exact agree_of_pos ht
  rintro ⟨k,l,h₁,h₂⟩ hi
  exact (mul_pos h₁ h₂).ne' (incident_products hu hv he hi k l)

end RankCompetition.NR01.Transfer.Wedge
