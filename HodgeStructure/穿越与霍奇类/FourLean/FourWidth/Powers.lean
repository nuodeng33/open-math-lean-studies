import FourWidth.Lower

namespace FourWidth

variable {I R K D : Type*} [CommRing R] [CommRing K] [CommRing D] [IsDomain D]
variable {π : R →+* D} {res : D →+* K}

def sample (X Y W : R) (N : ℕ) (i : Fin (N+1)) : R :=
  X^(i.val+1) + Y^(N-i.val+1) + W

theorem power_strict {x : D} (hx : x ≠ 0) (hh : res x = 0)
    (f : I → ℕ) (rel : I → I → Prop) {z : I → R}
    (hz : ∀ i, π (z i) = x ^ (f i + 1))
    (h : ∀ i j, rel i j → f i < f j) : Strict z rel π res := by
  constructor
  · intro i
    rw [hz]
    exact pow_ne_zero _ hx
  intro i j hij
  have hlt := h i j hij
  refine ⟨x ^ (f j - f i), ?_, ?_⟩
  · rw [hz,hz,← pow_add,show f i + 1 + (f j - f i) = f j + 1 by omega]
  rw [map_pow, hh, zero_pow (by omega : f j - f i ≠ 0)]

theorem annihilator {X Y : R} (hX : π X ≠ 0) (hXY : X * Y = 0) :
    π Y = 0 := by
  have h := congrArg π hXY
  rw [map_mul, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hX

variable {X Y W : R}

theorem forward (N : ℕ) (hX : π X ≠ 0) (hr : res (π X) = 0)
    (hXY : X * Y = 0) (hXW : X * W = 0) :
    Strict (sample X Y W N) (· < ·) π res := by
  apply power_strict hX hr Fin.val (· < ·) _ (fun _ _ h => h)
  intro i
  rw [sample,map_add,map_add,map_pow,map_pow,annihilator hX hXY,
      annihilator hX hXW,zero_pow (Nat.succ_ne_zero _),add_zero,add_zero]

theorem backward (N : ℕ) (hY : π Y ≠ 0) (hr : res (π Y) = 0)
    (hXY : X * Y = 0) (hYW : Y * W = 0) :
    Strict (sample X Y W N) (· > ·) π res := by
  have hYX : Y * X = 0 := by rw [mul_comm,hXY]
  apply power_strict hY hr (fun i : Fin (N+1) => N-i.val) (· > ·) _ (by
    intro i j h
    have hi := i.isLt
    change j.val < i.val at h
    omega)
  intro i
  rw [sample,map_add,map_add,map_pow,map_pow,annihilator hY hYX,
      annihilator hY hYW,zero_pow (Nat.succ_ne_zero _),zero_add,add_zero]

theorem flat (N : ℕ) (hW : π W ≠ 0) (hXW : X * W = 0) (hYW : Y * W = 0)
    (i : Fin (N+1)) : π (sample X Y W N i) = π W := by
  have hWX : W * X = 0 := by rw [mul_comm,hXW]
  have hWY : W * Y = 0 := by rw [mul_comm,hYW]
  rw [sample,map_add,map_add,map_pow,map_pow,annihilator hW hWX, annihilator hW hWY,
      zero_pow (Nat.succ_ne_zero _),zero_pow (Nat.succ_ne_zero _), zero_add,zero_add]

end FourWidth
