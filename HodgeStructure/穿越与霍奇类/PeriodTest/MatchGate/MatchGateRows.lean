import MatchGatePivot

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CommRing R] [Algebra K R] [Fintype ι]

def line (l : ι → K) (A : ι → R) : R :=
  ∑ i,algebraMap K R (l i)*A i

def batch : List (ι → K) → (ι → R) → R
  | [],_ => 1
  | l::T,A => line l A*batch T A

theorem line_mem {I : Ideal R} {A : ι → R} (ha : ∀ i,A i ∈ I)
    (l : ι → K) : line l A ∈ I :=
  I.sum_mem fun i _ => I.mul_mem_left _ (ha i)

theorem batch_mem {I : Ideal R} {A : ι → R} (ha : ∀ i,A i ∈ I)
    (T : List (ι → K)) : batch T A = 1 ∨ batch T A ∈ I := by
  cases T with
  | nil => exact Or.inl rfl
  | cons l T => exact Or.inr (I.mul_mem_right _ (line_mem ha l))

theorem principal_equiv {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {a b : R} (h : b-a ∈ principal a * I) : principal b = principal a := by
  obtain ⟨v,hv,he⟩ := Ideal.mem_span_singleton_mul.mp h
  have hb : b = (1+v)*a := by linear_combination -he
  have hu : IsUnit (1+v) := unit_cut hi (by simpa using hv)
  rw [hb, principal, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr hu,← Ideal.one_eq_top,one_mul]
  rfl

theorem line_close {A B : ι → R} {J : Ideal R} (h : ∀ i,B i-A i ∈ J)
    (l : ι → K) : line l B - line l A ∈ J := by
  unfold line
  rw [← Finset.sum_sub_distrib]
  exact J.sum_mem fun i _ => by rw [← mul_sub]; exact J.mul_mem_left _ (h i)

theorem batch_preserved {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    (T : List (ι → K)) {A B : ι → R}
    (h : ∀ i,B i-A i ∈ principal (batch T A)*I) :
    principal (batch T B) = principal (batch T A) := by
  induction T with
  | nil => rfl
  | cons l T ih =>
    simp only [batch,principal,← Ideal.span_singleton_mul_span_singleton] at h ⊢
    have hl : line l B - line l A ∈ principal (line l A)*I :=
      Ideal.mul_mono_left Ideal.mul_le_left (line_close h l)
    have ht := ih (fun i => Ideal.mul_mono_left Ideal.mul_le_right (h i))
    exact congrArg₂ (· * ·) (principal_equiv hi hl) ht

theorem linear_sum {A : ι → R} {l : ι → K} {z : R} {e : ι → Rˣ}
    (hs : ∑ i,A i = 0) (he : ∀ i,(1-algebraMap K R (l i)*z)*(e i : R)=1) :
    (∑ i,(e i : R)*A i) = z*line l (fun i => (e i : R)*A i) := by
  unfold line
  rw [Finset.mul_sum, ← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) hs
  intro i _
  linear_combination A i*he i

end MatchGate
