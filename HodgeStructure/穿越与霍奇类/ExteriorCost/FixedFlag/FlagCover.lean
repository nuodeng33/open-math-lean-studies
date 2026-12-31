import FlagFall

namespace FixedFlag

def EventuallyZero (a : ℕ → ℕ) : Prop := ∀ t, ∃ u, t ≤ u ∧ a u = 0

theorem constant_from {a : ℕ → ℕ} {s : ℕ} (h : ∀ t, s ≤ t → a (t+1) = a t) (n : ℕ)
    (hn : s ≤ n) : a n = a s := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hle ih => exact (h n hle).trans ih

theorem no_rise {a : ℕ → ℕ} (h₀ : EventuallyZero a) {u : ℕ}
    (hs : ∀ t, u ≤ t → a t ≤ a (t+1)) (t : ℕ) (ht : u ≤ t) : a t = 0 := by
  obtain ⟨n, hn, h⟩ := h₀ t
  have htn : a t ≤ a n := by
    clear h
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hle ih => exact ih.trans (hs j (ht.trans hle))
  omega

/- Surjectivity at one restriction step persists under multiplication. -/
def Stable (a : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ t, s ≤ t → a (t+1) = a t → a (t+1+1) = a (t+1)

theorem fall {a : ℕ → ℕ} (h₀ : EventuallyZero a) {s : ℕ}
    (hm : ∀ t, s ≤ t → a (t+1) ≤ a t) (hf : Stable a s)
    (t : ℕ) (ht : s ≤ t) : a (t+1) ≤ a t - 1 := by
  have h₁ := hm t ht
  by_cases h : a (t+1) = a t
  · have hc : ∀ n, t ≤ n → a (n+1) = a n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact h
      | succ j hle ih => exact hf j (ht.trans hle) ih
    obtain ⟨n, hn, hₙ⟩ := h₀ t
    have hk := constant_from hc n hn
    omega
  · omega

/- Entries are h^1 of the twisted canonical bundles in dimensions one,
two and three, and h^2 on the surface. -/
structure Flag where
  c : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  t : ℕ → ℕ
  pencil : ∀ i, c (i+1) ≤ c i - 1
  lower : ∀ i, u (i+1) ≤ u i + c i
  upper : ∀ i, t (i+1) ≤ t i + u i
  map : ∀ i, c i = 0 → v i ≤ v (i+1)
  vanU : EventuallyZero u
  vanV : EventuallyZero v
  vanT : EventuallyZero t
  regularU : ∀ i, c i = 0 → c (i+1) = 0 → u (i+2) = u (i+1) → u (i+3) = u (i+2)
  regularT : ∀ i, v i = 0 → u (i+1) = 0 → u (i+2) = 0 →
              t (i+3) = t (i+2) → t (i+4) = t (i+3)

def surface (x y : ℕ) : ℕ := y + triangle x

def three (x y z : ℕ) : ℕ :=
  z + ((x+1) * surface x y + triangle (surface x y))

def threshold (x y z : ℕ) : ℕ := x + surface x y + 3 + three x y z

theorem curve (f : Flag) (t : ℕ) : f.c t ≤ f.c 0 - t := by
  simpa using descent (a := f.c) (s := 0) (fun t _ => f.pencil t) t

theorem sections (f : Flag) (t : ℕ) (ht : f.c 0 ≤ t) : f.c t = 0 := by
  have g := curve f t
  omega

theorem surface_top (f : Flag) (t : ℕ) (ht : f.c 0 ≤ t) : f.v t = 0 :=
  no_rise f.vanV (fun i hi => f.map i (sections f i hi)) t ht

theorem surface_count (f : Flag) (t : ℕ) : f.u t ≤ surface (f.c 0) (f.u 0) := by
  have h := growth f.lower t
  have h' := credit f.c (s := 0) (p := f.c 0)
    (fun j => (curve f j).trans (Nat.sub_le _ _)) (fun j _ => f.pencil j) t
  rw [zero_mul] at h'
  unfold surface
  omega

theorem surface_drop (f : Flag) (t : ℕ) (ht : f.c 0 + 1 ≤ t) :
    f.u (t+1) ≤ f.u t - 1 := by
  apply fall f.vanU _ _ t ht
  · intro j hj
    have h := f.lower j
    rw [sections f j (by omega)] at h
    omega
  · rintro (_|j) hj
    · omega
    · exact f.regularU j (sections f j (by omega)) (sections f (j+1) (by omega))

theorem surface_done (f : Flag) (t : ℕ) (ht : f.c 0 + 1 + surface (f.c 0) (f.u 0) ≤ t) :
    f.u t = 0 :=
  expiry (surface_drop f) (surface_count f _) t ht

end FixedFlag
