import CrossRayPair
import Mathlib.Tactic.Ring

namespace CrossRay

structure Packet (N : ℤ) where
  d : ℤ
  e : ℤ
  b : ℤ
  hd : 0 < d
  hb : 0 < b
  lt : b < e
  order : d * e = N

variable {N : ℤ}

def area (r : Packet N) := r.d * r.b
def weight (r : Packet N) := N - r.d
def forced (r : Packet N) := r.d * (r.e-1-r.b)

def tally (f : Packet N → ℤ) : List (Packet N) → ℤ
 | [] => 0
 | r::rs => f r + tally f rs

theorem exact_order (r : Packet N) :
    forced r = weight r - area r := by
  unfold forced weight area
  calc
    _ = r.d * r.e - r.d - r.d * r.b := by ring
    _ = _ := by rw [r.order]

theorem total_order (rs : List (Packet N)) :
    tally forced rs = tally weight rs - tally area rs := by
  induction rs with
  | nil => simp [tally]
  | cons r rs ih => simp only [tally,exact_order]; omega

def paid (m : ℤ) : List (Packet N) → List ℤ → Prop
 | [], js => js = []
 | _::_, [] => False
 | r::rs, j::js => m * r.e * r.d ≤ j + m*(r.b+1)*r.d ∧ paid m rs js

theorem pay_bound {m : ℤ} {rs : List (Packet N)} {js : List ℤ}
    (h : paid m rs js) : m * tally forced rs ≤ js.sum := by
  induction rs generalizing js with
  | nil =>
    simp only [paid] at h
    simp [h,tally]
  | cons r rs ih =>
    cases js with
    | nil => exact False.elim h
    | cons j js =>
      obtain ⟨top,bot⟩ := h
      have one : m * forced r ≤ j := by
        calc
          _ = m * r.e * r.d - m*(r.b+1)*r.d := by unfold forced; ring
          _ ≤ _ := by omega
      have last := ih bot
      simp only [tally,List.sum_cons,Int.mul_add]
      omega

theorem all_covers (hn : 0 < N) (rs : List (Packet N))
    (s : tally area rs = N) {m : ℤ} (hm : 0 < m) {js : List ℤ}
    (p : paid m rs js) :
    m * (tally weight rs - 2*N) + m*N ≤ js.sum ∧
    m * (tally weight rs - 2*N) < js.sum := by
  have h := pay_bound p
  rw [total_order,s] at h
  have eq : m * (tally weight rs - 2*N) + m*N = m * (tally weight rs - N) := by ring
  have pos := Int.mul_pos hm hn
  omega

end CrossRay
