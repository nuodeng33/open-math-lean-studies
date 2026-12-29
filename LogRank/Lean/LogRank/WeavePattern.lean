module

public import LogRank.WeavePair
public import LogRank.WeaveWeight

/-! The sign in the crossed evaluation alternates with the number of extra pairs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

structure UnitPair (a : X → I → ℝ) (b₀ : Y → I → ℝ) (t : ℝ) : Prop where
  left : ∀ i, a i ⬝ᵥ a i = 1
  right : ∀ y, b₀ y ⬝ᵥ b₀ y = 1
  cross : ∀ i y, (a i ⬝ᵥ b₀ y)^2 = t^2

def layer (a : X → I → ℝ) (b₀ : Y → I → ℝ) (m n : ℕ) (p q : X × Y) :=
  (a p.1 ⬝ᵥ b₀ q.2) * (a p.1 ⬝ᵥ a q.1)^m * (b₀ p.2 ⬝ᵥ b₀ q.2)^n

def turn (j : ℕ) (F : U → U → ℝ) := if Even j then F else Function.swap F

theorem alternate {s u : ℝ} (hs : s^2 = t^2) (hu : u^2 = t^2) (j : ℕ) :
    s^(j+1) * u^j = (t^2)^j * (if Even j then s else u) := by
  by_cases hj : Even j
  · rw [ite_eq_left hj]
    obtain ⟨l,rfl⟩ := hj
    rw [pow_succ,← two_mul, pow_mul,pow_mul u,hs,hu,pow_mul]
    ring
  rw [ite_eq_right hj]
  obtain ⟨l,rfl⟩ := Nat.not_even_iff_odd.mp hj
  rw [pow_succ u,show 2*l+1+1=2*(l+1) by omega,pow_mul,pow_mul u,hs,hu]
  ring

theorem UnitPair.term (hc : UnitPair a b₀ t) (p q : X × Y)
    (hk : k ≤ min m n) :
    piece (a p.1) (b₀ p.2) (a q.1) (b₀ q.2) (m+1) n m k =
      (t^2)^k * turn k (layer a b₀ (m-k) (n-k)) p q := by
  have hm := (le_min_iff.mp hk).1
  rw [piece,show m+1-(m-k)=k+1 by omega,dotProduct_comm (b₀ p.2) (a q.1)]
  have h := alternate (hc.cross p.1 q.2) (hc.cross q.1 p.2) k
  cases Classical.em (Even k) with
  | inl he =>
    rw [turn,ite_eq_left he,layer]
    rw [ite_eq_left he] at h
    linear_combination ((a p.1 ⬝ᵥ a q.1)^(m-k)*(b₀ p.2 ⬝ᵥ b₀ q.2)^(n-k)) * h
  | inr he =>
    rw [turn,ite_eq_right he,Function.swap,layer,dotProduct_comm (a q.1) (a p.1),
      dotProduct_comm (b₀ q.2) (b₀ p.2)]
    rw [ite_eq_right he] at h
    linear_combination ((a p.1 ⬝ᵥ a q.1)^(m-k)*(b₀ p.2 ⬝ᵥ b₀ q.2)^(n-k)) * h

end LogRank.Weave
