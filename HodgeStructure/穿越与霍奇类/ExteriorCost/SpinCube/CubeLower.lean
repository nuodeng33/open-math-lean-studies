import Mathlib.Tactic.Linarith

namespace SpinCube

set_option maxHeartbeats 5000000

def env0 (s t : ℕ) : Prop :=
  s ≤ 1 ∧ s ≤ t ∧
   (1*t ≥ 1*s + 0)

def env1 (s t : ℕ) : Prop :=
  s ≤ 2 ∧ s ≤ t ∧
   (1*t ≥ 2*s + 0 ∨
    1*t ≥ 0*s + 2)

def env2 (s t : ℕ) : Prop :=
  s ≤ 4 ∧ s ≤ t ∧
   (1*t ≥ 3*s + 0 ∨
    2*t ≥ 1*s + 5 ∨
    1*t ≥ 0*s + 4)

def env3 (s t : ℕ) : Prop :=
  s ≤ 8 ∧ s ≤ t ∧
   (1*t ≥ 4*s + 0 ∨
    1*t ≥ 1*s + 3 ∨
    3*t ≥ 1*s + 17 ∨
    1*t ≥ 0*s + 8)

def env4 (s t : ℕ) : Prop :=
  s ≤ 16 ∧ s ≤ t ∧
   (1*t ≥ 5*s + 0 ∨
    2*t ≥ 3*s + 7 ∨
    3*t ≥ 2*s + 23 ∨
    4*t ≥ 1*s + 49 ∨
    1*t ≥ 0*s + 16)

def env5 (s t : ℕ) : Prop :=
  s ≤ 32 ∧ s ≤ t ∧
   (1*t ≥ 6*s + 0 ∨
    1*t ≥ 2*s + 4 ∨
    1*t ≥ 1*s + 10 ∨
    2*t ≥ 1*s + 36 ∨
    5*t ≥ 1*s + 129 ∨
    1*t ≥ 0*s + 32)

def env6 (s t : ℕ) : Prop :=
  s ≤ 64 ∧ s ≤ t ∧
   (1*t ≥ 7*s + 0 ∨
    2*t ≥ 5*s + 9 ∨
    3*t ≥ 4*s + 38 ∨
    4*t ≥ 3*s + 102 ∨
    5*t ≥ 2*s + 201 ∨
    6*t ≥ 1*s + 321 ∨
    1*t ≥ 0*s + 64)

theorem step1 {a b x y z : ℕ} (ha : env0 a x) (hb : env0 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env1 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  omega

theorem step2 {a b x y z : ℕ} (ha : env1 a x) (hb : env1 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env2 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs <;>
    rcases ht with ht | ht <;> omega

theorem step3 {a b x y z : ℕ} (ha : env2 a x) (hb : env2 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env3 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs <;>
    rcases ht with ht | ht | ht <;> omega

theorem step4 {a b x y z : ℕ} (ha : env3 a x) (hb : env3 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env4 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht <;> omega

theorem step5 {a b x y z : ℕ} (ha : env4 a x) (hb : env4 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env5 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht | ht <;> omega

theorem step6 {a b x y z : ℕ} (ha : env5 a x) (hb : env5 b y)
    (hi : x+y ≤ z) (hl : a+x ≤ z) (hr : b+y ≤ z) : env6 (a+b) z := by
  rcases ha with ⟨ha,hx,hs⟩
  rcases hb with ⟨hb,hy,ht⟩
  refine ⟨by omega,by omega,?_⟩
  rcases hs with hs | hs | hs | hs | hs | hs <;>
    rcases ht with ht | ht | ht | ht | ht | ht <;> omega

end SpinCube
