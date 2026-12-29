module

public import RankCompetition.TR05.JetTerminalNetLastCapacity

/-!
Rewrite the dimension inequality in terms of the common size of a window,
the sum of passive lengths, and the rows left after the full primary tests.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

structure Bounds (A B C r G : ℕ) where
  H : ℕ
  R : ℕ
  M : ℕ
  p : ℕ
  u : ℕ
  spatial : A*B = r+H
  occupied : r = R+M
  deficit : r = C+p
  window : (G+2)*r = A*R
  omitted : A*M = (A-G-2)*r
  remainder : R+u = B+G*(B-1)
  width : A*(u+2) ≤ H
  majority : H ≤ r
  room : H*p+A*M ≤ r*u+H*M
  slack : A*(A-G-2+1) ≤ H ∨ A ∣ r
  arms : 2 ≤ G ∨ A ∣ r ∨ (G+2 < A ∧ 0 < u)

theorem budget (ha : 3 ≤ A) (hab : A ≤ B) (hcr : C < r)
    (hd : r*(A+B+C-2) ≤ A*B*C) (hg : 1 ≤ G) (he : G+1 < A)
    (hw : A ∣ (G+2)*r)
    (hl : G*(A*B-r-A)+2*A ≤ r) (hu : r ≤ (G+1)*(A*B-r-A)+A)
    (hs : A*(A-G-1) ≤ A*B-r ∨ A ∣ r)
    (ht : 2 ≤ G ∨ A ∣ r ∨ (G+2 < A ∧ r < (G+1)*(A*B-r-A)+A)) :
    Nonempty (Bounds A B C r G) := by
  obtain ⟨R,hR⟩ := hw
  let H := A*B-r
  have h₁ : G*(H-A)+2*A ≤ r := hl
  have h₂ : r ≤ (G+1)*(H-A)+A := hu
  rw [add_mul,one_mul] at h₂
  have hH : 2*A ≤ H := by omega
  have h₃ : A*B = r+H := by unfold H at *; omega
  have h₄ : H ≤ r := by
    have h := Nat.mul_le_mul_right (H-A) hg
    rw [one_mul] at h
    omega
  have h₅ : R ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [← hR]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨M,hM⟩ := Nat.exists_eq_add_of_le h₅
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hcr.le
  have h₆ : A*M = (A-G-2)*r := by
    nlinarith only [hR, congrArg (A*·) hM, congrArg (·*r) (show A-G-2+(G+2)=A by omega)]
  have h₇ : A*(B+G*(B-1))+r = A*R+G*(H-A)+H := by
    nlinarith only [hR,h₃,congrArg (G*·) h₃,
      congrArg (fun x => A*G*x) (show B-1+1=B by omega),
      congrArg (G*·) (show H-A+A=H by omega)]
  have h₈ : R ≤ B+G*(B-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    omega
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le h₈
  have h₉ : r+A*u = G*(H-A)+H := by rw [h,mul_add] at h₇; omega
  refine ⟨⟨H,R,M,p,u,h₃,hM,hp,hR,h₆,h.symm,?_,h₄,?_,?_,?_⟩⟩
  · rw [mul_add, mul_two]
    omega
  · have hh : R+u+G = (G+1)*B := by
      nlinarith only [h,congrArg (G*·) (show B-1+1=B by omega)]
    nlinarith only [hd,hR,congrArg (r*·) hh,congrArg (B*·) hR,
      congrArg (r*·) (show A+B+C-2+2=A+B+C by omega),
      congrArg (A*·) hM,congrArg (R*·) h₃,congrArg (C*·) h₃,
      congrArg (H*·) hM,congrArg (H*·) hp]
  · rw [show A-G-2+1=A-G-1 by omega]
    exact hs
  · rcases ht with h|h|⟨h',h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨h',?_⟩)
      have hx : r < (G+1)*(H-A)+A := h
      rw [add_mul,one_mul] at hx
      by_contra! hz
      rw [show u=0 by omega,mul_zero] at h₉
      omega

end Window

end RankCompetition.TR05.Jet.Terminal
