import JetLiftBoundary
namespace JetLift

variable {X V C P U : Type*} {K H : ℕ → Type*}
    [AddCommGroup X] [AddCommGroup V] [AddCommGroup C] [AddCommGroup P]
    [AddCommGroup U] [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (H m)]
    (M : MatchData X V C P U K H)

/-- Components of the relative target outside the stated range vanish.
Lower components factor through the truncated logarithmic groups. -/
structure Components (M : MatchData X V C P U K H) (n t : ℕ)
    (B : Type*) [AddCommGroup B] (G : ℕ → Type*) (R : ℕ → ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i m, AddCommGroup (R i m)] where
  source : B →+ V
  lift : ∀ v, M.relative t v = 0 → ∃ y, source y = v
  pieces : ∀ a m, H m →+ R a m
  separate : ∀ m h, (∀ a, pieces a m h = 0) → h = 0
  high : ∀ a m h, n ≤ a → pieces a m h = 0
  small : ∀ a, a < n → Flank.{_, 0, 0, 0, 0} (G a)
  middle : ∀ a (_m : ℕ), (a < n) → B →+ G a
  last : ∀ a m, G a →+ R a m
  route : ∀ a m (ha : a < n) y,
    pieces a m (M.relative m (source y)) = last a m (middle a m ha y)

variable {n t : ℕ} {B : Type*} [AddCommGroup B]
    {G : ℕ → Type*} {R : ℕ → ℕ → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i m, AddCommGroup (R i m)]
    (D : Components M n t B G R)

include D in
theorem forces_all (m : ℕ) (v : V) (hz : M.relative t v = 0) :
    M.relative m v = 0 := by
  obtain ⟨y,rfl⟩ := D.lift v hz
  apply D.separate
  intro a
  rcases Nat.lt_or_ge a n with ha|ha
  · rw [D.route a m ha,flank_zero (D.small a ha) (D.middle a m ha y),map_zero]
  · exact D.high _ _ _ ha

include D in
theorem same_witness (x : X) (v : V) :
    M.place t x = value M t v ↔ ∀ m, M.place m x = value M m v :=
  simultaneous M (forces_all M D) x v

include D in
theorem finite_kernel (x : X) :
    M.place t x = 0 ↔ ∀ m, M.place m x = 0 :=
  all_kernels M (forces_all M D) x

include D in
theorem same_at_every_multiple (v : V) (d : ℕ) :
    (∃ x, M.place t x = d • value M t v) ↔
    ∃ x, ∀ m, M.place m x = d • value M m v := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    simpa only [map_nsmul] using (same_witness M D x (d • v)).mp
      (by rw [map_nsmul,hx])
  · rintro ⟨x,h⟩
    exact ⟨x,h t⟩

theorem level_four (F : Components M 42 4 B G R) (v : V) :
    (∀ x, M.place 4 x = value M 4 v ↔ ∀ m, M.place m x = value M m v) ∧
    (∀ x, M.place 4 x = 0 ↔ ∀ m, M.place m x = 0) ∧
    (∀ d : ℕ, (∃ x, M.place 4 x = d • value M 4 v) ↔
      ∃ x, ∀ m, M.place m x = d • value M m v) :=
  ⟨fun x => same_witness M F x v, finite_kernel M F, same_at_every_multiple M F v⟩

end JetLift
