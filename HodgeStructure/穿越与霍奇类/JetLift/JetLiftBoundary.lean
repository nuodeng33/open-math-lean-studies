import JetLiftSlice
namespace JetLift

/-- X is the ambient integral group, V the relative negative cyclic
input. Its images in the relative groups are interpreted using the
relative Chern isomorphisms on the thickened divisors. -/
structure MatchData (X V C P U : Type*) (K H : ℕ → Type*)
    [AddCommGroup X] [AddCommGroup V] [AddCommGroup C] [AddCommGroup P]
    [AddCommGroup U] [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (H m)] where
  place : ∀ m, X →+ K m
  relative : ∀ m, V →+ H m
  forget : ∀ m, H m →+ K m
  faces : X →+ C
  seen : ∀ m, K m →+ C
  same : ∀ m x, seen m (place m x) = faces x
  vanish : ∀ m z, seen m (forget m z) = 0
  forgetX : U →+ X
  ambient : U →+ V
  lifting : ∀ x, faces x = 0 → ∃ u, forgetX u = x
  square : ∀ m u, forget m (relative m (ambient u)) = place m (forgetX u)
  boundary : P →+ V
  fromPrev : ∀ m z, forget m z = 0 → ∃ p, relative m (boundary p) = z
  prevZero : ∀ m p, forget m (relative m (boundary p)) = 0

variable {X V C P U : Type*} {K H : ℕ → Type*}
    [AddCommGroup X] [AddCommGroup V] [AddCommGroup C] [AddCommGroup P]
    [AddCommGroup U] [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (H m)]
    (M : MatchData X V C P U K H)

def value (m : ℕ) : V →+ K m := (M.forget m).comp (M.relative m)

theorem value_ambient (m : ℕ) (u : U) :
    value M m (M.ambient u) = M.place m (M.forgetX u) :=
  M.square m u

theorem value_prev (m : ℕ) (p : P) : value M m (M.boundary p) = 0 :=
  M.prevZero m p

theorem find_ambient (n : ℕ) (x : X) (v : V) (eq : M.place n x = value M n v) :
    ∃ u, M.forgetX u = x :=
  M.lifting x (by rw [← M.same n x,eq]; exact M.vanish _ _)

theorem correct_boundary (n : ℕ) (w : V) (hz : value M n w = 0) :
    ∃ p, M.relative n (w - M.boundary p) = 0 ∧
      ∀ m, value M m (w - M.boundary p) = value M m w := by
  obtain ⟨p,hp⟩ := M.fromPrev n (M.relative n w) hz
  exact ⟨p,by rw [map_sub,hp,sub_self],fun m => by rw [map_sub,value_prev,sub_zero]⟩

theorem kernel_transfer {n m : ℕ}
    (kill : ∀ w, M.relative n w = 0 → M.relative m w = 0)
    (w : V) (hz : value M n w = 0) : value M m w = 0 := by
  obtain ⟨p,hp,he⟩ := correct_boundary M n w hz
  rw [← he m]
  exact (congrArg (M.forget m) (kill _ hp)).trans (map_zero _)

theorem matching {n m : ℕ}
    (kill : ∀ w, M.relative n w = 0 → M.relative m w = 0)
    (x : X) (v : V) (eq : M.place n x = value M n v) : M.place m x = value M m v := by
  obtain ⟨u,rfl⟩ := find_ambient M n x v eq
  have h := kernel_transfer M kill (M.ambient u - v)
    (by rw [map_sub,value_ambient,eq,sub_self])
  rwa [map_sub,value_ambient,sub_eq_zero] at h

theorem simultaneous {n : ℕ}
    (kill : ∀ m w, M.relative n w = 0 → M.relative m w = 0)
    (x : X) (v : V) :
    M.place n x = value M n v ↔ ∀ m, M.place m x = value M m v :=
  ⟨fun h m => matching M (kill m) x v h,fun h => h n⟩

theorem all_kernels {n : ℕ}
    (kill : ∀ m w, M.relative n w = 0 → M.relative m w = 0)
    (x : X) : M.place n x = 0 ↔ ∀ m, M.place m x = 0 := by
  simpa only [map_zero] using (simultaneous M kill x 0)

end JetLift
