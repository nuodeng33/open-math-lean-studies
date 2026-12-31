import FlagCover

namespace FixedFlag

theorem three_count (f : Flag) (t : ℕ) :
    f.t t ≤ three (f.c 0) (f.u 0) (f.t 0) := by
  have h := growth f.upper t
  have h' := credit f.u (surface_count f) (surface_drop f) t
  unfold three
  omega

theorem three_drop (f : Flag) (i : ℕ)
    (hi : f.c 0 + surface (f.c 0) (f.u 0) + 3 ≤ i) :
    f.t (i+1) ≤ f.t i - 1 := by
  apply fall f.vanT _ _ i hi
  · intro j hj
    have h := f.upper j
    rw [surface_done f j (by omega)] at h
    omega
  · rintro (_|(_|j)) hj
    · omega
    · omega
    · exact f.regularT j (surface_top f j (by omega))
        (surface_done f (j+1) (by omega)) (surface_done f (j+2) (by omega))

theorem three_done (f : Flag) (i : ℕ)
    (hi : threshold (f.c 0) (f.u 0) (f.t 0) ≤ i) :
    f.t i = 0 :=
  expiry (three_drop f) (three_count f _) i hi

/- For each extra dimension the row is h² of the negative twists.
The first row is dual to h¹ on the threefold. -/
structure Higher (f : Flag) where
  row : ℕ → ℕ → ℕ
  start : ∀ t, row 0 t = f.t t
  vanishing : ∀ i, EventuallyZero (row i)
  restrict : ∀ i t, row i t = 0 → row (i+1) t ≤ row (i+1) (t+1)

theorem higher_zero {f : Flag} (h : Higher f) (d i : ℕ)
    (hi : threshold (f.c 0) (f.u 0) (f.t 0) ≤ i) :
    h.row d i = 0 := by
  induction d generalizing i with
  | zero => exact (h.start _).trans (three_done f i hi)
  | succ j ih =>
    exact no_rise (h.vanishing (j+1)) (fun t ht => h.restrict j t (ih t ht)) i hi

theorem thickness {f : Flag} (h : Higher f) {m : ℕ}
    (hm : threshold (f.c 0) (f.u 0) (f.t 0) ≤ m) (d : ℕ) :
    ∀ j, m ≤ j → h.row d j = 0 :=
  fun j hj => higher_zero h d j (hm.trans hj)

theorem obstruction {f : Flag} (h : Higher f) {m d : ℕ}
    (hn : ∃ j, m ≤ j ∧ 0 < h.row d j) :
    m < threshold (f.c 0) (f.u 0) (f.t 0) := by
  by_contra! hm
  obtain ⟨j,hj,hne⟩ := hn
  rw [thickness h hm d j hj] at hne
  exact Nat.lt_irrefl _ hne

end FixedFlag
