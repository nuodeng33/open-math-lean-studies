import KSFinalPsNumerics

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

theorem generated_const (A : Rules R P d) (n : ℕ) : A.G (n : R) := by
  induction n with
  | zero => simpa using A.zero
  | succ n hn => simpa using A.add hn A.one

/-- Equal-rank generated differences can be reduced on both sides at once.
The determinant of each side is preserved. -/
theorem compress (A : Rules R P d) {p q : R}
    (hp : A.G p) (hq : A.G q) (he : A.rk p = A.rk q) :
    ∃ u v : R, A.G u ∧ A.G v ∧ A.rk u = (d : ℤ) ∧ A.rk v = (d : ℤ) ∧
      A.det u = A.det p ∧ A.det v = A.det q ∧ p - q = u - v := by
  let t := ((d : ℤ) - A.rk p).toNat
  let n := (A.rk p - d).toNat
  have hu : A.rk (p + (t : R)) = (d : ℤ) + n := by
    rw [map_add,map_natCast]
    unfold t n
    omega
  have hv : A.rk (q + (t : R)) = (d : ℤ) + n := by
    rw [map_add,map_natCast,← he]
    unfold t n
    omega
  refine ⟨p + (t : R) - n,q + (t : R) - n,
    A.remove (A.add hp (generated_const A t)) hu,
    A.remove (A.add hq (generated_const A t)) hv, ?_, ?_, ?_, ?_, by ring⟩
  · rw [map_sub,hu,map_natCast,add_sub_cancel_right]
  · rw [map_sub,hv,map_natCast,add_sub_cancel_right]
  · rw [map_sub,map_add,det_const,det_const,add_zero,sub_zero]
  · rw [map_sub,map_add,det_const,det_const,add_zero,sub_zero]

theorem reduced_pair (A : Rules R P d) {x : R} (hx : A.rk x = 0) :
    ∃ u v : R, A.G u ∧ A.G v ∧ A.rk u = (d : ℤ) ∧ A.rk v = (d : ℤ) ∧ x = u - v := by
  obtain ⟨p,q,hp,hq,rfl⟩ := untwist A x
  rw [map_sub,sub_eq_zero] at hx
  obtain ⟨u,v,hu,hv,ru,rv,_,_,he⟩ := compress A hp hq hx
  exact ⟨u,v,hu,hv,ru,rv,he⟩

end ClassSchedule
end KSFinal
