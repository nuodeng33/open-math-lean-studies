module

public import LogRank.RelayWeights

/-! Three exact partial protocols square the uncovered fraction at a constant cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] {w u : X → ℕ} {A B C : Finset X}

def Fits (n : ℕ) (w : X → ℕ) (A : Finset X) := n * mass (debt w A) ≤ mass w

theorem more (u : X → ℕ) (A : Finset X) (n : ℕ) (h : 0 < mass w) :
    0 < mass (raise w u A n) := by rw [raised];omega

theorem improve (ha : Fits n w A) (hb : Fits n (raise w w A n) B)
    (hc : Fits n (raise (raise w w A n) w B n) C) (hm : k*6 ≤ n*n) :
    Fits k w (together A B C) := by
  have hh := order w A B C n
  have h₂ : mass (raise w w A n) ≤ 2*mass w := by
    rw [raised,two_mul]
    exact Nat.add_le_add_left ha _
  have h₃ : mass (raise (raise w w A n) w B n) ≤ 4*mass w := by
    have hx := budget_mono (A := B) (show ∀ x, w x ≤ raise w w A n x from
      fun _ => Nat.le_add_right _ _)
    have he := (Nat.mul_le_mul_left _ hx).trans (hb.trans h₂)
    rw [raised]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [← mul_assoc,mul_comm 6 k]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_add]
  exact (Nat.add_le_add (hb.trans h₂) (hc.trans h₃)).trans_eq (by ring)

variable [Fintype Y] {f : X → Y → Bool}

def Wide (f : X → Y → Bool) (n c : ℕ) :=
  ∀ (w : X → ℕ) (v : Y → ℕ), 0 < mass w → 0 < mass v →
    ∃ A B, Fits n w A ∧ Fits n v B ∧ Patch f A B c

theorem Wide.next (h : Wide f (8*m) c) : Wide f (8*(m*m)) (4+c) := by
  intro w v hw hv
  obtain ⟨A,A',ha,ha',p⟩ := h w v hw hv
  obtain ⟨B,B',hb,hb',r⟩ := h _ _ (more w A _ hw) (more v A' _ hv)
  obtain ⟨C,C',hc,hc',s⟩ := h _ _ (more w B _ (more w A _ hw)) (more v B' _ (more v A' _ hv))
  have ht : 8*(m*m)*6 ≤ 8*m*(8*m) := by nlinarith
  refine ⟨_,_,improve ha hb hc ht,improve ha' hb' hc' ht,?_⟩
  apply majority
  intro i
  fin_cases i
  · exact p
  · exact r
  · exact s

end LogRank.Relay
