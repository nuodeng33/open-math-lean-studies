import KSFinalPsPair

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

theorem single_step (A : Rules R P d) {u v : R}
    (hu : A.G u) (ru : A.rk u = (d : ℤ)) (rv : A.rk v = (d : ℤ))
    {m : ℕ} (hc : A.G (block d A.l (m / (2*d)) (m % (2*d)) - v)) :
    A.G (base d A.l m + (u - v)) := by
  let w := block d A.l (m / (2*d)) (m % (2*d))
  have hw : A.rk (u + (w - v)) = (d : ℤ) + d := by
    rw [map_add,map_sub,ru,rv]
    unfold w
    rw [rank_block A _ _ (residue_lt A m)]
    omega
  rw [base,show w - (d : R) + (u - v) = u + (w - v) - d by ring]
  exact A.remove (A.add hu hc) hw

theorem single (A : Rules R P d) {x : R} (hx : A.rk x = 0) :
    ∃ M : ℕ, ∀ m ≥ M, A.G (base d A.l m + x) := by
  obtain ⟨u,v,hu,hv,ru,rv,rfl⟩ := reduced_pair A hx
  obtain ⟨t,ht⟩ := A.dual hv rv
  exact ⟨2*d*t,fun m hm => single_step A hu ru rv
    (ht _ (threshold A hm) _ (residue_lt A m))⟩

def ExactAt (A : Rules R P d) (x : R) (m : ℕ) : Prop :=
  A.G (base d A.l m + x) ∧ A.rk (base d A.l m + x) = (d : ℤ) ∧
    A.det (base d A.l m + x) = m • A.h

theorem exact_of_generated (A : Rules R P d) {x : R} (hr : A.rk x = 0)
    (he : A.det x = 0) {m : ℕ} (hg : A.G (base d A.l m + x)) : ExactAt A x m :=
  ⟨hg,by rw [map_add,hr,add_zero,rank_base],by rw [map_add,he,add_zero,det_base]⟩

theorem exact_eventual (A : Rules R P d) {x : R}
    (hr : A.rk x = 0) (he : A.det x = 0) :
    ∃ M : ℕ, ∀ m ≥ M, ExactAt A x m := by
  obtain ⟨M,hM⟩ := single A hr
  exact ⟨M,fun m hm => exact_of_generated A hr he (hM m hm)⟩

end ClassSchedule
end KSFinal
