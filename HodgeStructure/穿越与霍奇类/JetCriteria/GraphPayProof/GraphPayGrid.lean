import GraphPayInt

namespace GraphPay

/-- A basis after integral Smith decomposition, including contractible blocks. -/
structure Skeleton (X : Type*) where
  grade : X → ℤ
  mate : X → X
  twice : Function.Involutive mate
  wt : X → ℤ
  nn : ∀ i, 0 ≤ wt i
  other : ∀ i, wt i ≠ 0 → wt (mate i) = 0
  shift : ∀ i, wt i ≠ 0 → grade (mate i) = grade i - 1

variable {X Y : Type*} (A : Skeleton X) (B : Skeleton Y)

def Sized (d : ℤ) (F : Y → X → ℤ) : Prop :=
  ∀ j i, F j i ≠ 0 → B.grade j = A.grade i + d

def Chain (F : Y → X → ℤ) : Prop :=
  ∀ j i, B.wt j * F j i = A.wt i * F (B.mate j) (A.mate i)

def change (H : Y → X → ℤ) (j : Y) (i : X) : ℤ :=
  B.wt (B.mate j) * H (B.mate j) i + A.wt i * H j (A.mate i)

def pick (F : Y → X → ℤ) (j : Y) (i : X) : ℤ :=
  if B.wt j ≠ 0 then left (B.wt j) (A.wt i) (F (B.mate j) i)
  else if A.wt (A.mate i) ≠ 0 then
    right (B.wt (B.mate j)) (A.wt (A.mate i)) (F j (A.mate i))
  else 0

def modAt (j : Y) (i : X) : ℤ := modulus (B.wt (B.mate j)) (A.wt i)

def normal (F : Y → X → ℤ) (j : Y) (i : X) : ℤ :=
  F j i % modAt A B j i

theorem degree_one {F : Y → X → ℤ} (hs : Sized A B 0 F) :
    Sized A B 1 (pick A B F) := by
  intro j i h
  unfold pick at h
  split at h
  next hj =>
    have hv : F (B.mate j) i ≠ 0 := by
      intro hv
      simp [hv, left] at h
    have a := hs _ _ hv
    have b := B.shift j hj
    omega
  next =>
    split at h
    next hi =>
      have hv : F j (A.mate i) ≠ 0 := by
        intro hv
        simp [hv, right] at h
      have a := hs _ _ hv
      have b := A.shift _ hi
      rw [A.twice] at b
      omega
    next => exact (h rfl).elim

theorem simultaneous {F : Y → X → ℤ} (hc : Chain A B F) (j : Y) (i : X) :
    F j i + change A B (pick A B F) j i = normal A B F j i := by
  unfold normal modAt change
  rw [← add_assoc]
  by_cases hp : B.wt (B.mate j) = 0
  · rw [hp, zero_mul, add_zero]
    by_cases hq : A.wt i = 0
    · simp [hq, modulus]
    by_cases hb : B.wt j = 0
    · have hr := reduce 0 (A.wt i) (F j i)
      simpa [pick, hb, A.twice i, hq, hp] using hr
    · have hx : 0 < B.wt j := lt_of_le_of_ne (B.nn _) (Ne.symm hb)
      have hy : 0 < A.wt i := lt_of_le_of_ne (A.nn _) (Ne.symm hq)
      have ha := A.other i hq
      have hl := linked hx hy (hc j i)
      simpa [pick, hb, ha] using hl
  · have h1 := B.other _ hp
    rw [B.twice] at h1
    have hr := reduce (B.wt (B.mate j)) (A.wt i) (F j i)
    by_cases hq : A.wt i = 0
    · simpa [pick, hp, hq, B.twice j] using hr
    · simpa [pick, hp, hq, h1, B.twice j, A.twice i] using hr

end GraphPay
