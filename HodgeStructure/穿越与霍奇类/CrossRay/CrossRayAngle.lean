import CrossRayGeneral

namespace CrossRay

theorem subpower {e k b r s j : ℤ} (he : 0 < e)
    (hk : 0 < k) (hb : b < e) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (eq : r + s + j * e = k*b) :
    e - k - r - s ≤ k * (e - 1 - b) := by
  have small := Int.mul_lt_mul_of_pos_left hb hk
  have t : j < k := by
    by_contra! no
    have v := Int.mul_le_mul_of_nonneg_right no (Int.le_of_lt he)
    omega
  have sub := Int.mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) (Int.le_of_lt he)
  rw [Int.add_mul,Int.one_mul] at sub
  rw [Int.mul_sub,Int.mul_sub,Int.mul_one]
  omega

def Admissible (e b m v : ℤ) :=
   ∀ k r s j : ℤ, 0 < k → k < e → 0 ≤ r → 0 ≤ s →
     r+s+j*e=k*b → m*(e-k-r-s) ≤ k*v

theorem local_min {e b m v : ℤ} (hb : 0 < b) (bl : b < e)
    (hm : 0 ≤ m) : Admissible e b m v ↔ m*(e-1-b) ≤ v := by
  constructor
  · intro h
    have z := h 1 b 0 0 (by omega) (by omega) hb.le (by omega) (by ring)
    simpa only [Int.sub_zero, Int.one_mul] using z
  · intro h k r s j hk _ hr hs he
    have l := subpower (by omega : 0 < e) hk bl hr hs he
    calc
     _ ≤ m*(k*(e-1-b)) := Int.mul_le_mul_of_nonneg_left l hm
     _ = k*(m*(e-1-b)) := by ring
     _ ≤ _ := Int.mul_le_mul_of_nonneg_left h hk.le

variable {N : ℤ}

def test (m : ℤ) : List (Packet N) → List ℤ → Prop
 | [], js => js = []
 | _::_, [] => False
 | r::rs, j::js => Admissible r.e r.b (m*r.d) j ∧ test m rs js

theorem costs {m : ℤ} (hm : 0 ≤ m) {rs : List (Packet N)} {js : List ℤ}
    (h : test m rs js) : paid m rs js := by
  induction rs generalizing js with
  | nil => exact h
  | cons r rs ih =>
    cases js with
    | nil => exact False.elim h
    | cons j js =>
      obtain ⟨u,t⟩ := h
      have w := (local_min r.hb r.lt (Int.mul_nonneg hm r.hd.le)).mp u
      refine ⟨?_,ih t⟩
      calc
       _ = m*r.d*(r.e-1-r.b) + m*(r.b+1)*r.d := by ring
       _ ≤ _ := Int.add_le_add_right w _

theorem exclude {m : ℤ} (hn : 0 < N) (hm : 0 < m) {rs : List (Packet N)}
    (s : tally area rs = N) :
    ¬ ∃ js, test m rs js ∧ js.sum ≤ m * (tally weight rs - 2*N) := by
  rintro ⟨js,h,z⟩
  exact Int.not_le.mpr (all_covers hn rs s hm (costs hm.le h)).2 z

end CrossRay
