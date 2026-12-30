import IsoChernGrade

/-! For divisors, injectivity of the Betti realization allows a Chow
splitting by taking explicit restrictions to the three coordinate axes. -/
noncomputable section
namespace IsoChern.Space

variable {I K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {S : Space K B} (e : I → S.Eval)

/-- Only divisor classes have to be detected. No such injectivity is used
for any higher Chow class. -/
def DetectDivisors : Prop :=
  ∀ u : K, (∀ i, (e i).ev (S.ch 1 u) = 0) → S.ch 1 u = 0

theorem DetectDivisors.eq {e : I → S.Eval} (h : DetectDivisors e)
    {u v : K} (test : ∀ i, (e i).ev (S.ch 1 u) = (e i).ev (S.ch 1 v)) :
    S.ch 1 u = S.ch 1 v := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  intro i
  rw [map_sub, map_sub, test i, sub_self]

theorem picard_of_detection (h : DetectDivisors e)
    (degrees : ∀ i u, ∃ v, (e i).ev (S.ch 1 u) = Triple.grade 1 v) : S.Picard := by
  intro u
  refine ⟨S.ch 1 (S.c (S.b u)), S.ch 1 (S.c (S.a u)), S.ch 1 (S.b (S.a u)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_add, ← map_add]
    apply h.eq
    intro i
    obtain ⟨v, hv⟩ := degrees i u
    simp only [map_add, ch, S.fa, S.fb, S.fc, (e i).left, (e i).right, (e i).last]
    rw [show (e i).ev (component S.total 1 u) = _ from hv]
    exact Triple.split_first v
  · rw [← S.fb]
    apply h.eq
    intro i
    simp only [ch, S.fc, S.fb, (e i).right, (e i).last]
    rfl
  · rw [← S.fc]
    apply h.eq
    intro i
    simp only [ch, S.fc, (e i).last, Triple.clearZ_twice]
  · rw [← S.fa]
    apply h.eq
    intro i
    simp only [ch, S.fc, S.fa, (e i).left, (e i).last]
    rfl
  · rw [← S.fc]
    apply h.eq
    intro i
    simp only [ch, S.fc, (e i).last, Triple.clearZ_twice]
  · rw [← S.fa]
    apply h.eq
    intro i
    simp only [ch, S.fb, S.fa, (e i).left, (e i).right]
    rfl
  · rw [← S.fb]
    apply h.eq
    intro i
    simp only [ch, S.fb, (e i).right, Triple.clearY_twice]

end IsoChern.Space
