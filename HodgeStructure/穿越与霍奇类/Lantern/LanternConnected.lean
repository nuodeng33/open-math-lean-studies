import LanternNineteen

namespace Lantern

set_option maxRecDepth 4000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 520

def rangeP (p : ℕ) := p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19

def mask : ℕ → ℕ
  | 3 => mask3
  | 5 => mask5
  | 7 => mask7
  | 11 => mask11
  | 13 => mask13
  | 17 => mask17
  | 19 => mask19
  | _ => 0

variable {p : ℕ} {P : ℕ → Prop}

theorem orbit (hp : rangeP p) (hh : closed p P) (h0 : P (vertex p 1 1)) :
    seen P (mask p) ∧ all p (mask p) = true := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨got3 hh h0,cover3⟩
  · exact ⟨got5 hh h0,cover5⟩
  · exact ⟨got7 hh h0,cover7⟩
  · exact ⟨got11 hh h0,cover11⟩
  · exact ⟨got13 hh h0,cover13⟩
  · exact ⟨got17 hh h0,cover17⟩
  · exact ⟨got19 hh h0,cover19⟩

theorem every (hp : rangeP p) (hh : closed p P) (h0 : P (vertex p 1 1)) :
    ∀ a b, legal p a b = true → P (vertex p a b) := by
  obtain ⟨u,v⟩ := orbit hp hh h0
  exact centers u v

theorem small (hp : rangeP p) (hs : p ≤ 13) :
    (List.range (2 ^ width p)).all (mask p).testBit = true := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | omega

theorem cube (hp : rangeP p) (hs : p ≤ 13) (hh : closed p P)
    (h0 : P (vertex p 1 1)) {x : ℕ} (hx : x < 2 ^ width p) : P x :=
  (orbit hp hh h0).1 x (List.all_eq_true.mp (small hp hs) x (List.mem_range.mpr hx))

def covered (p : ℕ) := (List.range (2 ^ width p)).filter (mask p).testBit

theorem counts : (covered 17).length = 208 ∧ (covered 19).length = 312 := by decide

theorem marked (hp : rangeP p) (hh : closed p P) (h0 : P (vertex p 1 1))
    (x : ℕ) (hx : x ∈ covered p) : P x :=
  (orbit hp hh h0).1 x (List.mem_filter.mp hx).2

theorem effect (p a b i j : ℕ) (hj : j < width p) :
    (flip (vertex p a b) i).testBit j =
      if i=j then !(plus p a b (j+1)) else plus p a b (j+1) := by
  rw [change, read p a b j hj]

end Lantern
