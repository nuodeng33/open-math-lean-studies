import CubeLower

namespace SpinCube

set_option maxHeartbeats 5000000

def env7 (s t : ℕ) : Prop :=
  s ≤ 128 ∧ s ≤ t ∧
   (1*t ≥ 8*s + 0 ∨
    1*t ≥ 3*s + 5 ∨
    3*t ≥ 5*s + 47 ∨
    1*t ≥ 1*s + 35 ∨
    5*t ≥ 3*s + 303 ∨
    3*t ≥ 1*s + 261 ∨
    7*t ≥ 1*s + 769 ∨
    1*t ≥ 0*s + 128)

def env8 (s t : ℕ) : Prop :=
  s ≤ 256 ∧ s ≤ t ∧
   (1*t ≥ 9*s + 0 ∨
    2*t ≥ 7*s + 11 ∨
    1*t ≥ 2*s + 19 ∨
    4*t ≥ 5*s + 187 ∨
    5*t ≥ 4*s + 443 ∨
    2*t ≥ 1*s + 275 ∨
    7*t ≥ 2*s + 1291 ∨
    8*t ≥ 1*s + 1793 ∨
    1*t ≥ 0*s + 256)

def env9 (s t : ℕ) : Prop :=
  s ≤ 512 ∧ s ≤ t ∧
   (1*t ≥ 10*s + 0 ∨
    1*t ≥ 4*s + 6 ∨
    3*t ≥ 7*s + 68 ∨
    2*t ≥ 3*s + 122 ∨
    1*t ≥ 1*s + 126 ∨
    3*t ≥ 2*s + 634 ∨
    7*t ≥ 3*s + 2116 ∨
    4*t ≥ 1*s + 1542 ∨
    9*t ≥ 1*s + 4097 ∨
    1*t ≥ 0*s + 512)

theorem step7 {a b x y z : ℕ} (ha : env6 a x) (hb : env6 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env7 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht | ht | ht | ht <;> omega

theorem step8 {a b x y z : ℕ} (ha : env7 a x) (hb : env7 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env8 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> omega

theorem step9 {a b x y z : ℕ} (ha : env8 a x) (hb : env8 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env9 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht <;> omega

end SpinCube
