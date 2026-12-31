import CubeUpper

namespace SpinCube

/-- A subset of the n-dimensional cube, encoded by its two slices. -/
def Subset : ℕ → Type
  | 0 => Bool
  | n+1 => Subset n × Subset n

def size : (n : ℕ) → Subset n → ℕ
  | 0, a => Bool.toNat a
  | n+1, a => size n a.1 + size n a.2

def included : (n : ℕ) → Subset n → Subset n → Prop
  | 0, a, b => Bool.toNat a ≤ Bool.toNat b
  | n+1, a, b => included n a.1 b.1 ∧ included n a.2 b.2

/-- The second set contains every vertex of the first and all its neighbours.
The first two conditions are within-slice, the last two flip the last bit. -/
def covers : (n : ℕ) → Subset n → Subset n → Prop
  | 0, a, b => included 0 a b
  | n+1, a, b => covers n a.1 b.1 ∧ covers n a.2 b.2 ∧
                    included n a.1 b.2 ∧ included n a.2 b.1

theorem monotone {n : ℕ} {a b : Subset n} (h : included n a b) :
    size n a ≤ size n b := by
  induction n with
  | zero =>
    change Bool at a b
    cases a <;> cases b <;> simp [included,size] at *
  | succ n ih => exact Nat.add_le_add (ih h.1) (ih h.2)

theorem base {a b : Subset 0} (h : covers 0 a b) : env0 (size 0 a) (size 0 b) := by
  change Bool at a b
  cases a <;> cases b <;> simp [covers,included,size,env0] at *

def valid (n : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b : Subset n}, covers n a b → P (size n a) (size n b)

theorem deepen {n : ℕ} {P Q : ℕ → ℕ → Prop}
    (h : valid n P)
    (hp : ∀ {a b x y z : ℕ}, P a x → P b y →
      x+y ≤ z → a+x ≤ z → b+y ≤ z → Q (a+b) z) : valid (n+1) Q := by
  intro a b hab
  have h₁ := h hab.1
  have h₂ := h hab.2.1
  have h₃ := monotone hab.2.2.1
  have h₄ := monotone hab.2.2.2
  rw [size,size]
  exact hp h₁ h₂ le_rfl (by omega) (by omega)

theorem nine : valid 9 env9 := by
  have h0 : valid 0 env0 := base
  have h1 : valid 1 env1 := deepen h0 (Q := env1) step1
  have h2 : valid 2 env2 := deepen h1 (Q := env2) step2
  have h3 : valid 3 env3 := deepen h2 (Q := env3) step3
  have h4 : valid 4 env4 := deepen h3 (Q := env4) step4
  have h5 : valid 5 env5 := deepen h4 (Q := env5) step5
  have h6 : valid 6 env6 := deepen h5 (Q := env6) step6
  have h7 : valid 7 env7 := deepen h6 (Q := env7) step7
  have h8 : valid 8 env8 := deepen h7 (Q := env8) step8
  have h9 : valid 9 env9 := deepen h8 (Q := env9) step9
  exact @h9

theorem central {a b : Subset 9} (h : covers 9 a b)
    (hs : 129 ≤ size 9 a) (ht : size 9 a ≤ 256) :
    size 9 a + 126 ≤ size 9 b := by
  have hh := nine h
  unfold env9 at hh
  omega

theorem large {a b : Subset 9} (h : covers 9 a b)
    (hs : 256 ≤ size 9 a) :
    382 ≤ size 9 b := by
  have hh := nine h
  unfold env9 at hh
  omega

end SpinCube
