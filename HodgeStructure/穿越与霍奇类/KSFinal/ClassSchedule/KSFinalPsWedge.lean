import KSFinalPsSingle

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

theorem exact_threshold (A : Rules R P d) {p q : R} {b m : ℕ}
    (hp : A.G p) (hq : A.G q) (he : A.rk p = A.rk q)
    (dp : A.det p = b • A.h) (dq : A.det q = b • A.h) (hm : 2 * d * b ≤ m) :
    ExactAt A (p - q) m := by
  obtain ⟨u,v,hu,hv,ru,rv,_,dv,eq⟩ := compress A hp hq he
  apply exact_of_generated A (by rw [map_sub,he,sub_self]) (by rw [map_sub,dp,dq,sub_self])
  rw [eq]
  exact single_step A hu ru rv (A.wedge hv rv (dv.trans dq) _ (threshold A hm)
    _ (residue_lt A m))

theorem generated_sum (A : Rules R P d) {ι : Type*} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, A.G (f i)) : A.G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.zero
  | @insert i s h hs =>
    rw [Finset.sum_insert h]
    exact A.add (hf i (by simp)) (hs (fun j hj => hf j (by simp [hj])))

theorem det_sum (A : Rules R P d) {ι : Type*} {s : Finset ι} {f : ι → R} {b : ℕ}
    (hf : ∀ i ∈ s, A.det (f i) = b • A.h) :
    A.det (∑ i ∈ s, f i) = (s.card * b) • A.h := by
  rw [map_sum, Finset.sum_congr rfl hf, Finset.sum_const, ← mul_nsmul, Nat.mul_comm b]

theorem signed_threshold (A : Rules R P d) {ι : Type*} {s : Finset ι}
    {f g : ι → R} {b m : ℕ} (hf : ∀ i ∈ s, A.G (f i)) (hg : ∀ i ∈ s, A.G (g i))
    (hr : ∀ i ∈ s, A.rk (f i) = A.rk (g i))
    (df : ∀ i ∈ s, A.det (f i) = b • A.h)
    (dg : ∀ i ∈ s, A.det (g i) = b • A.h)
    (hm : 2 * d * (s.card * b) ≤ m) :
    ExactAt A (∑ i ∈ s, (f i - g i)) m := by
  rw [Finset.sum_sub_distrib]
  apply exact_threshold A (generated_sum A hf) (generated_sum A hg) _ (det_sum A df)
    (det_sum A dg) hm
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl hr

end ClassSchedule
end KSFinal
