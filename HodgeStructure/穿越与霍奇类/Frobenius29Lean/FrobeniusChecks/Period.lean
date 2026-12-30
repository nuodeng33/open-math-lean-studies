import FrobeniusChecks.Prime

namespace FrobeniusChecks

def total (r : Row) (j : Nat) : Nat :=
  r.1*j%29 + r.2.1*j%29 + r.2.2.1*j%29 + r.2.2.2*j%29

def height (r : Row) (i : Fin 4) (j : Nat) : Nat :=
  let (a,b,c,d) := r
  let u := if i.val = 1 then b else if i.val = 2 then c else d
  let v := a*j%29 + u*j%29
  if i.val = 0 then 29 else (v-29)+(29-v)

def Cross (r s : Row) (i : Fin 4) (j k : Nat) : Prop :=
  total r j = 58 ∧ total r k = 58 ∧ total s j = 58 ∧ total s k = 58 ∧
  ∀ w : Fin 4, height r i j * height s w k ≠ height r i k * height s w j

def Separate (r s : Row) (i : Fin 4) (j k : Nat) : Prop :=
  total r j = 58 ∧ total r k = 58 ∧ total s j = 58 ∧ total s k = 58 ∧
  ∀ (w : Fin 4) (e f : Nat), 0 < e →
      ¬(e * height r i j = f * height s w j ∧ e * height r i k = f * height s w k)

theorem separate_of_cross {r s : Row} {i : Fin 4} {j k : Nat}
    (h : Cross r s i j k) : Separate r s i j k := by
  obtain ⟨ha,hb,hc,hd,hx⟩ := h
  refine ⟨ha,hb,hc,hd,?_⟩
  rintro w e f he ⟨hu,hv⟩
  apply hx w
  apply Nat.eq_of_mul_eq_mul_left he
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, hu, hv]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem crossed :
    Cross (scale (1,2,7,19) 12) (1,2,7,19) 1 3 4 ∧
    Cross (scale (1,4,26,27) 12) (1,4,26,27) 3 1 2 ∧
    Cross (scale (1,4,5,19) 12) (1,7,24,26) 2 1 2 ∧
    Cross (scale (1,4,7,17) 6) (1,12,18,27) 2 1 2 := by
  unfold Cross
  decide +kernel

theorem separate_all :
    Separate (scale (1,2,7,19) 12) (1,2,7,19) 1 3 4 ∧
    Separate (scale (1,4,26,27) 12) (1,4,26,27) 3 1 2 ∧
    Separate (scale (1,4,5,19) 12) (1,7,24,26) 2 1 2 ∧
    Separate (scale (1,4,7,17) 6) (1,12,18,27) 2 1 2 :=
  ⟨separate_of_cross crossed.1, separate_of_cross crossed.2.1,
    separate_of_cross crossed.2.2.1, separate_of_cross crossed.2.2.2⟩

end FrobeniusChecks
