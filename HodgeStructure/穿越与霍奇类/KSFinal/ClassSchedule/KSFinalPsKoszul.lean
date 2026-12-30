import KSFinalPsBasic

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

def Difference (A : Rules R P d) (x : R) : Prop :=
  ∃ p q : R, A.G p ∧ A.G q ∧ x = p - q

theorem diff_add (A : Rules R P d) {x y : R}
    (hx : Difference A x) (hy : Difference A y) : Difference A (x + y) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hx
  obtain ⟨a,b,ha,hb,rfl⟩ := hy
  exact ⟨p+a,q+b,A.add hp ha,A.add hq hb, by ring⟩

theorem diff_defect (A : Rules R P d) {x : R}
    (hx : Difference A x) (k : ℕ) : Difference A ((1 - A.l ^ k) * x) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hx
  exact ⟨p + A.l ^ k * q, q + A.l ^ k * p, A.add hp (A.twist hq k),
    A.add hq (A.twist hp k), by ring⟩

theorem diff_defect_pow (A : Rules R P d) {x : R}
    (hx : Difference A x) (k j : ℕ) : Difference A ((1 - A.l ^ k) ^ j * x) := by
  induction j with
  | zero => simpa using hx
  | succ j hj =>
    rw [pow_succ', mul_assoc]
    exact diff_defect A hj k

theorem untwist_step (A : Rules R P d) {x : R} {k : ℕ}
    (hx : Difference A (A.l ^ k * x)) (j : ℕ) :
    Difference A (x - (1 - A.l ^ k) ^ j * x) := by
  induction j with
  | zero => exact ⟨0,0,A.zero,A.zero,by simp⟩
  | succ j hj =>
    rw [show x - (1 - A.l ^ k) ^ (j + 1) * x =
      (x - (1 - A.l ^ k) ^ j * x) + (1 - A.l ^ k) ^ j * (A.l ^ k * x)
      by rw [pow_succ]; ring]
    exact diff_add A hj (diff_defect_pow A hx k j)

/-- No multiple and no residual twist. -/
theorem untwist (A : Rules R P d) (x : R) : Difference A x := by
  obtain ⟨k,hk⟩ := A.resolve x
  have hu := untwist_step A (x := x) (k := k) hk (d + 1)
  simpa only [A.koszul,zero_mul,sub_zero] using hu

end ClassSchedule
end KSFinal
