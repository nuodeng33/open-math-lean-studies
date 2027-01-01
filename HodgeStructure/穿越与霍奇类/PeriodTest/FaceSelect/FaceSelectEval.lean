import FaceSelectRank

/-! Fine homogeneous pieces evaluated at a point. A row of the auxiliary
torus acts with the opposite weight on its own slack variable. -/

namespace FaceSelect

variable {D R K : Type*} [AddCommMonoid D] [Monoid R] [Field K]

/-- The fixed equations and reductive invariance are incorporated in each part. -/
structure Grading (D R : Type*) [AddCommMonoid D] [Monoid R] where
  cost : D →+ ℕ
  part : D → Set R
  mul : ∀ ⦃d e p q⦄, p ∈ part d → q ∈ part e → p * q ∈ part (d + e)

def seen (G : Grading D R) (x : R →* K) : Set D :=
  {d | 0 < G.cost d ∧ ∃ p ∈ G.part d, x p ≠ 0}

theorem seen_closed (G : Grading D R) (x : R →* K) : Closed (seen G x) := by
  rintro d e ⟨h, p, hp, hxp⟩ ⟨_, q, hq, hxq⟩
  refine ⟨?_, p * q, G.mul hp hq, ?_⟩
  · rw [map_add]
    exact lt_of_lt_of_le h (Nat.le_add_right ..)
  · rw [map_mul]
    exact mul_ne_zero hxp hxq

variable {I : Type*} [Fintype I]

def zeroAt (y : I → K) : Set I := {i | y i = 0}

def slackVal (y : I → K) (m : I → ℕ) : K := ∏ i, y i ^ m i

theorem slack_nonzero (y : I → K) (m : I → ℕ) :
    slackVal y m ≠ 0 ↔ ∀ i ∈ zeroAt y, m i = 0 := by
  rw [slackVal, Finset.prod_ne_zero_iff]
  constructor
  · intro h i hi
    by_contra hn
    apply h i (Finset.mem_univ _)
    rw [show y i = 0 from hi, zero_pow hn]
  · intro h i _
    by_cases hi : y i = 0
    · rw [h i hi, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ hi

def Total (G : Grading D R) (d : D) (m : I → ℕ) :=
  G.cost d + ∑ i, m i

def Full (G : Grading D R) (x : R →* K) (L : I → D →+ ℤ) (y : I → K)
    (d : D) (p : R) (m : I → ℕ) : Prop :=
  p ∈ G.part d ∧ 0 < Total G d m ∧
    (∀ i, L i d = (m i : ℤ)) ∧ x p * slackVal y m ≠ 0

theorem drop_slack {G : Grading D R} {x : R →* K} {L : I → D →+ ℤ}
    {y : I → K} {d : D} {p : R} {m : I → ℕ}
    (h0 : ∀ d, G.cost d = 0 → ∀ i, L i d ≤ 0)
    (h : Full G x L y d p m) : d ∈ seen G x ∧ Feasible L (zeroAt y) d := by
  obtain ⟨hp, hpos, hl, hxy⟩ := h
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  refine ⟨⟨?_, p, hp, hx⟩, ?_, ?_⟩
  · by_contra! hz
    have hc : G.cost d = 0 := by omega
    have hm : m = 0 := by
      funext i
      have hi := h0 d hc i
      rw [hl] at hi
      change m i = 0
      omega
    simp [Total, hc, hm] at hpos
  · intro i
    rw [hl]
    exact Int.natCast_nonneg _
  · intro i hi
    rw [hl, (slack_nonzero y m).mp hy i hi, Int.natCast_zero]

theorem add_slack {G : Grading D R} {x : R →* K} {L : I → D →+ ℤ}
    {y : I → K} {d : D}
    (hd : d ∈ seen G x) (hf : Feasible L (zeroAt y) d) :
    ∃ p m, Full G x L y d p m := by
  obtain ⟨hc, p, hp, hx⟩ := hd
  let m := fun i => (L i d).toNat
  refine ⟨p, m, hp, lt_of_lt_of_le hc (Nat.le_add_right ..), ?_, ?_⟩
  · exact fun i => (Int.toNat_of_nonneg (hf.1 i)).symm
  · apply mul_ne_zero hx
    apply (slack_nonzero y m).mpr
    intro i hi
    simp [m, hf.2 i hi]

end FaceSelect
