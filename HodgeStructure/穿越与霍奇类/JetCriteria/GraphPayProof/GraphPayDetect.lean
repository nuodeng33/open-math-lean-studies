import GraphPayGrid

namespace GraphPay

variable {X Y : Type*} (A : Skeleton X) (B : Skeleton Y)

/-- n = 0 denotes integral coefficients.
An x-fold column is a cycle mod n if n divides wt i times x.
On the target the coordinate of a boundary is a multiple of wt (mate j). -/
def allCoefficients (F G : Y → X → ℤ) : Prop :=
  ∀ (j : Y) (i : X) (n x : ℤ), n ∣ A.wt i * x →
    ∃ u v : ℤ, (F j i - G j i) * x = B.wt (B.mate j) * u + n * v

def test (j : Y) (i : X) : ℤ :=
  if A.wt i = 0 then B.wt (B.mate j) else A.wt i

def onGenerators (F G : Y → X → ℤ) : Prop :=
  ∀ j i, ∃ u v : ℤ, F j i - G j i = B.wt (B.mate j) * u + test A B j i * v

def homotopic (F G : Y → X → ℤ) : Prop :=
  ∃ H, Sized A B 1 H ∧ ∀ j i, F j i + change A B H j i = G j i

theorem observe {F G : Y → X → ℤ} (h : homotopic A B F G) :
    allCoefficients A B F G := by
  obtain ⟨H, _, hk⟩ := h
  intro j i n x hnx
  obtain ⟨a, ha⟩ := hnx
  refine ⟨-(H (B.mate j) i * x), -(H j (A.mate i) * a), ?_⟩
  rw [← hk j i]
  unfold change
  have hm := congrArg (fun y => H j (A.mate i) * y) ha
  linarith

theorem select_one {F G : Y → X → ℤ} (h : allCoefficients A B F G) :
    onGenerators A B F G := by
  intro j i
  have ht : test A B j i ∣ A.wt i * 1 := by
    unfold test
    split
    next hi => simp [hi]
    next => simp
  simpa only [mul_one] using h j i _ 1 ht

theorem detect {F G : Y → X → ℤ} (h : onGenerators A B F G) :
    normal A B F = normal A B G := by
  funext j i
  obtain ⟨u,v,huv⟩ := h j i
  unfold normal modAt modulus
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, huv]
  apply Int.emod_eq_zero_of_dvd
  apply Int.dvd_add
  · exact Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _)
  · apply Int.dvd_mul_of_dvd_left
    unfold test
    split
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _

theorem recover {F G : Y → X → ℤ} (hf : Sized A B 0 F) (hg : Sized A B 0 G)
    (cf : Chain A B F) (cg : Chain A B G)
    (hn : normal A B F = normal A B G) :
    homotopic A B F G := by
  refine ⟨fun j i => pick A B F j i - pick A B G j i, ?_, ?_⟩
  · intro j i
    by_cases h : pick A B F j i = 0
    · by_cases k : pick A B G j i = 0
      · simp [h, k]
      · exact fun _ => degree_one A B hg j i k
    · exact fun _ => degree_one A B hf j i h
  · intro j i
    have eq1 := simultaneous A B cf j i
    have eq2 := simultaneous A B cg j i
    rw [hn] at eq1
    unfold change at eq1 eq2 ⊢
    linarith

end GraphPay
