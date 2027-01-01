import FaceSelectBudget

/-! Pointwise transfer of a null-cone test. Only independent equality tests on
the original point occur. Neither closed-orbit projection nor saturation of
the semigroup of nonvanishing degrees is needed. -/

namespace FaceSelect

variable {I J D R K : Type*} [Fintype J] [Fintype I]
  [AddCommMonoid D] [Monoid R] [Field K]

def EqSeen (G : Grading D R) (x : R →* K) (L : I → D →+ ℤ)
    (s : Finset I) (e : D) : Prop :=
  e ∈ seen G x ∧ ∀ i ∈ s, L i e = 0

def EqTest (G : Grading D R) (x : R →* K) (A : I → J → ℤ)
    (u : D →+ (J → ℤ)) (N : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ Fintype.card J → LinearIndepOn ℚ (row A) (s : Set I) →
    (∃ d, EqSeen G x (weight A u) s d) →
    ∃ e, EqSeen G x (weight A u) s e ∧ G.cost e ≤ N

theorem detect {G : Grading D R} {A : I → J → ℤ}
    {u : D →+ (J → ℤ)} {B N : ℕ}
    {x : R →* K} {y : I → K}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u)
    (ht : EqTest G x A u N)
    (h : ∃ d p m, Full G x (weight A u) y d p m) :
    ∃ e q n, Full G x (weight A u) y e q n ∧
      Total G e n ≤ (1 + Fintype.card I * B) * N := by
  obtain ⟨d, p, m, hf⟩ := h
  obtain ⟨hd, hfd⟩ := drop_slack (weight_zero ha hu) hf
  obtain ⟨a, ha', _, s, hs, hc, hi, hrest⟩ :=
    compress (seen_closed G x) ⟨d, hd, hfd⟩
  obtain ⟨e, ⟨he, hz⟩, hsmall⟩ := ht s hc hi
    ⟨a, ha', fun i him => (mem_tight _ _ _).mp (hs him)⟩
  obtain ⟨q, n, hn⟩ := add_slack he (hrest e he hz)
  exact ⟨e, q, n, hn, total_le ha hu hn hsmall⟩

/-- Positive-degree invariants may first be supplied as sums of weighted
homogeneous terms. Nonvanishing of a single term follows at the same point. -/
theorem from_sum {G : Grading D R} {A : I → J → ℤ}
    {u : D →+ (J → ℤ)} {B N : ℕ} {x : R →* K} {y : I → K}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u)
    (ht : EqTest G x A u N)
    {ι : Type*} (s : Finset ι) (d : ι → D) (p : ι → R) (m : ι → I → ℕ)
    (hparts : ∀ k ∈ s, p k ∈ G.part (d k) ∧ 0 < Total G (d k) (m k) ∧
      ∀ i, weight A u i (d k) = (m k i : ℤ))
    (hne : (∑ k ∈ s, x (p k) * slackVal y (m k)) ≠ 0) :
    ∃ e q n, Full G x (weight A u) y e q n ∧
      Total G e n ≤ (1 + Fintype.card I * B) * N := by
  apply detect ha hu ht
  by_contra h
  apply hne
  apply Finset.sum_eq_zero
  intro k hk
  by_contra hterm
  obtain ⟨hp, hd, hl⟩ := hparts k hk
  exact h ⟨d k, p k, m k, hp, hd, hl, hterm⟩

end FaceSelect
