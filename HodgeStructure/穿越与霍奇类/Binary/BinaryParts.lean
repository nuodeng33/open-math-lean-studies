import BinaryBalance
import Mathlib.Data.Fintype.Sum

namespace Binary
variable {I : Type*} [Fintype I] {q B : ℕ} {u v a b : I → ℕ}

def joined (q B : ℕ) (u v : I → ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x y : J → I → ℕ),
    (∀ j, valid q (x j) (y j)) ∧
    (∀ j, (∑ i, x j i) + (∑ i, y j i) ≤ B) ∧
    (∀ i, (∑ j, x j i) = u i) ∧ (∀ i, (∑ j, y j i) = v i)

theorem merge (h : joined q B u v) (g : joined q B a b) :
    joined q B (u + a) (v + b) := by
  obtain ⟨J,inst,x,y,h1,h2,h3,h4⟩ := h
  obtain ⟨L,inst',z,w,g1,g2,g3,g4⟩ := g
  refine ⟨J ⊕ L,inferInstance,Sum.elim x z,Sum.elim y w,?_,?_,?_,?_⟩
  · exact fun j => Sum.rec h1 g1 j
  · exact fun j => Sum.rec h2 g2 j
  · intro i
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,h3,g3,Pi.add_apply]
  · intro i
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,h4,g4,Pi.add_apply]

variable [DecidableEq I]

def packet (n : ℕ) (a i : I) := if a = i then n else 0

theorem mass (n : ℕ) (a : I) : ∑ i, packet n a i = n := by
  simp [packet]

theorem sum_packets (r : I → ℕ) (n : ℕ) (i : I) :
    ∑ x : UnitsOf r, packet n x.1 i = n * r i := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [packet, mul_comm]
  · intro j _ e
    simp [packet,e]
  · simp

theorem packet_valid (i j : I) :
    valid q (packet q i) (packet q j) := by
  refine ⟨?_,by rw [mass,mass]⟩
  intro k
  unfold packet Nat.ModEq
  split_ifs <;> simp

end Binary
