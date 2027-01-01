import EightCoreResult

namespace EightCore
set_option maxHeartbeats 1500000

-- Three independent row/column signs and five independent pairs of signs.
structure Pattern where
  s₂ : Fin 2
  s₃ : Fin 2
  t₂ : Fin 2
  k₁₂ : Fin 4
  k₂₁ : Fin 4
  k₂₂ : Fin 4
  k₃₁ : Fin 4
  k₃₂ : Fin 4

def direct (r : Pattern) : Core :=
  ⟨label r.k₁₂ 1 2 0 r.t₂, label r.k₂₁ 2 1 r.s₂ 0,
    label r.k₂₂ 2 2 r.s₂ r.t₂, label r.k₃₁ 3 1 r.s₃ 0, label r.k₃₂ 3 2 r.s₃ r.t₂⟩

def index (r : Pattern) : Nat :=
  r.k₁₂.val + 4*r.k₂₁.val + 16*r.k₂₂.val + 64*r.k₃₁.val + 256*r.k₃₂.val +
             1024*r.s₂.val + 2048*r.s₃.val + 4096*r.t₂.val

theorem index_short (r : Pattern) : index r < 8192 := by
  unfold index
  omega

theorem label_residue {x y a b c d u v : Nat}
    (h : x % 4 = y % 4) (ha : a % 2 = b % 2) (hc : c % 2 = d % 2) :
    label x u v a c = label y u v b d := by
  have h₁ : x%2 = y%2 := by omega
  have h₂ : (x/2)%2 = (y/2)%2 := by omega
  have h₃ : ∀ s z, signed s (z+a) = signed s (z+b) := by
    intro s z
    unfold signed
    rw [show (z+a)%2=(z+b)%2 by omega]
  have h₄ : ∀ s z, signed s (z+c) = signed s (z+d) := by
    intro s z
    unfold signed
    rw [show (z+c)%2=(z+d)%2 by omega]
  unfold label
  dsimp only
  rw [h₁,h₂,h₃,h₄]

theorem unpack_index (r : Pattern) : unpack (index r) = direct r := by
  unfold unpack index direct
  dsimp only
  congr 1 <;> apply label_residue <;> omega

theorem normalized_minimum (x : Pattern) :
    ∃ u, Nat.gcd u 420 = 1 ∧ 1596 ≤ total (direct x) u := by
  rw [← unpack_index]
  exact min_score (index x) (index_short x)

theorem normalized_pair (x : Pattern) (a b : Nat) (ha : 0 < a) (ha' : a < 420) :
    ∃ u, Nat.gcd u 420 = 1 ∧ total (direct x) u + (a*u)%420 + (b*u)%420 ≠ 1680 := by
  rw [← unpack_index]
  exact no_pair (index x) a b (index_short x) ha ha'

theorem normalized_opposite (x y : Pattern) (h : gaps (direct x) (direct y) ≤ 2) :
    ∃ u, Nat.gcd u 420 = 1 ∧ 2520 < total (direct x) u + total (direct y) u := by
  rw [← unpack_index,← unpack_index y] at h ⊢
  exact no_opposite (index x) (index y) (index_short x) (index_short y) h

theorem normalized_double (x y : Pattern) (h : gaps (direct x) (direct y) ≤ 1)
    (a : Nat) :
    ∃ u, Nat.gcd u 420 = 1 ∧
      2940 < total (direct x) u + total (direct y) u + 2*((a*u)%420) := by
  rw [← unpack_index,← unpack_index y] at h ⊢
  exact no_double (index x) (index y) (index_short x) (index_short y) h a

theorem one_slot_control (x y : Pattern) (h : gaps (direct x) (direct y) ≤ 1) (u : Nat)
    (hu : 1596 ≤ total (direct x) u) : 1177 ≤ total (direct y) u := by
  have := total_change (direct x) (direct y) u
  omega

theorem normalized_average (x y : Pattern) (h : gaps (direct x) (direct y) ≤ 1) :
    ∃ u, Nat.gcd u 420 = 1 ∧ 2520 + 210 < total (direct x) u + total (direct y) u := by
  obtain ⟨u,hu,s⟩ := normalized_minimum x
  have := one_slot_control x y h u s
  exact ⟨u, hu, by omega⟩

theorem normalized_three (x y z : Pattern)
    (hy : gaps (direct x) (direct y) ≤ 1) (hz : gaps (direct x) (direct z) ≤ 1)
    (a b c : Nat) (ha : 0 < a) (hb : b ≤ a) (hc : c ≤ a) :
    ∃ u, Nat.gcd u 420 = 1 ∧
     (a+b+c)*1260 < a*total (direct x) u + b*total (direct y) u + c*total (direct z) u := by
  obtain ⟨u,hu,s⟩ := normalized_minimum x
  have ha' := Nat.mul_le_mul_left a s
  have hb' := Nat.mul_le_mul_left b (one_slot_control x y hy u s)
  have hc' := Nat.mul_le_mul_left c (one_slot_control x z hz u s)
  exact ⟨u,hu,by omega⟩

end EightCore
