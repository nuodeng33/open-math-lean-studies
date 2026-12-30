import KSFinalPsWedge
import Mathlib.Algebra.Module.BigOperators

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

theorem generated_mul (A : Rules R P d) {p : R} (hp : A.G p) (a : ℕ) :
    A.G (a • p) := by
  induction a with
  | zero => simpa using A.zero
  | succ n hn => rw [succ_nsmul]; exact A.add hn hp

theorem signed_copies (A : Rules R P d) {ι : Type*} {s : Finset ι}
    {f g : ι → R} {b a m : ℕ} (hf : ∀ i ∈ s, A.G (f i)) (hg : ∀ i ∈ s, A.G (g i))
    (hr : ∀ i ∈ s, A.rk (f i) = A.rk (g i))
    (df : ∀ i ∈ s, A.det (f i) = b • A.h)
    (dg : ∀ i ∈ s, A.det (g i) = b • A.h)
    (hm : 2 * d * (s.card * (a * b)) ≤ m) :
    ExactAt A (a • ∑ i ∈ s, (f i - g i)) m := by
  rw [Finset.smul_sum]
  simp only [smul_sub]
  refine signed_threshold A (b := a*b) (f := fun i => a • f i) (g := fun i => a • g i)
    (fun i hi => generated_mul A (hf i hi) a)
    (fun i hi => generated_mul A (hg i hi) a) ?_ ?_ ?_ hm
  · intro i hi
    rw [map_nsmul,map_nsmul,hr i hi]
  · intro i hi
    rw [map_nsmul,df i hi,← mul_nsmul,Nat.mul_comm]
  · intro i hi
    rw [map_nsmul,dg i hi,← mul_nsmul,Nat.mul_comm]

/-- Both signs on the same range of degrees. The output multiplier
does not depend on the degree chosen in that range. -/
theorem projected (A : Rules R P d) {ι : Type*} {s : Finset ι}
    {f g : ι → R} {b a : ℕ} {u : R} {z : ℤ}
    (hf : ∀ i ∈ s, A.G (f i)) (hg : ∀ i ∈ s, A.G (g i))
    (hr : ∀ i ∈ s, A.rk (f i) = A.rk (g i))
    (df : ∀ i ∈ s, A.det (f i) = b • A.h)
    (dg : ∀ i ∈ s, A.det (g i) = b • A.h)
    (hproj : a • (∑ i ∈ s, (f i - g i)) = z • u) :
    ∀ m ≥ 2 * d * s.card * a * b,
      ExactAt A (z • u) m ∧ ExactAt A ((-z) • u) m := by
  intro m hm
  rw [show 2*d*s.card*a*b = 2*d*(s.card*(a*b)) by ring] at hm
  rw [neg_smul, ← hproj]
  refine ⟨signed_copies A hf hg hr df dg hm, ?_⟩
  have e : -(∑ i ∈ s, (f i - g i)) = ∑ i ∈ s, (g i - f i) := by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,neg_sub]
  rw [← smul_neg,e]
  exact signed_copies A hg hf (fun i hi => (hr i hi).symm) dg df hm

end ClassSchedule
end KSFinal
