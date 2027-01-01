import ShortSpanSpace

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I] {A : J → I → ℤ} {N h : ℕ}

def offset {r : ℕ} (z : ℤ) (hz : |z| ≤ r) : Fin (2 * r + 1) :=
  ⟨(z + (r : ℤ)).toNat, by have := abs_le.mp hz; omega⟩

theorem recover {r : ℕ} {z w : ℤ} {hz : |z| ≤ r} {hw : |w| ≤ r}
    (he : offset z hz = offset w hw) : z = w := by
  have t : (z + (r : ℤ)).toNat = (w + (r : ℤ)).toNat := congrArg Fin.val he
  have := abs_le.mp hz
  have := abs_le.mp hw
  omega

def code (ha : ∀ j, limited h (A j)) (s : Finset J) (t : Finset I)
    (x : I → Fin (N + 1)) :
    (s → Fin (2 * (Fintype.card I * h * N) + 1)) × (t → Fin (N + 1)) :=
  (fun j => offset _ (read_bound (ha j) x), fun i => x i)

theorem decode (ha : ∀ j, limited h (A j)) {s : Finset J} {t : Finset I}
    (hs : ∀ f : Dual ℚ (Dual ℚ (I → ℚ)),
      (∀ j ∈ s, f (form (A j)) = 0) → ∀ j, f (form (A j)) = 0)
    (ht : ∀ z ∈ short A N, (∀ i ∈ t, z i = 0) → z = 0) :
    Function.Injective (code (N := N) ha s t) := by
  intro x y he
  have hz : lift (point x - point y) ∈ full A := by
    apply (full_test _ _).2
    apply hs (Dual.eval ℚ (I → ℚ) _)
    intro j hj
    have hxy : value (A j) (point x) = value (A j) (point y) :=
      recover (hz := read_bound (ha j) x) (hw := read_bound (ha j) y)
        (congrFun (congrArg Prod.fst he) ⟨j,hj⟩)
    change form (A j) (lift (point x - point y)) = 0
    rw [sub_read, hxy, sub_self]
  have hu : lift (point x - point y) ∈ short A N :=
    Submodule.subset_span ⟨_, ⟨hz, diff_bound x y⟩, rfl⟩
  have hzero : lift (point x - point y) = 0 := by
    apply ht _ hu
    intro i hi
    have hxy : x i = y i := congrFun (congrArg Prod.snd he) ⟨i,hi⟩
    simp [lift, point, hxy]
  ext i
  have hi := congrFun hzero i
  simpa [lift, point, sub_eq_zero, Fin.ext_iff] using hi

end ShortSpan
