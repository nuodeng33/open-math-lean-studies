module

public import RankCompetition.TR05.JetTerminalNetLastPeriodic

/-!
When the mean row length is integral, choose the number of primary receivers
by division by the constant left width minus one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

variable {n : ℕ}

theorem integral_bounds (ha : 3 ≤ A) (hab : A ≤ B) (hc : C < A*n)
    (hd : A*n*(A+B+C-2) ≤ A*B*C) (hw : B < 2*n) :
    2 ≤ B-n ∧ B-n ≤ n-1 ∧ n ≤ (A-1)*(B-n-1) := by
  have h₀ : 0 < n := by omega
  have h₁ : n*(A+B+C-2) ≤ B*C := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    rw [← mul_assoc, ← mul_assoc]
    exact hd
  have hn : n < B := by
    by_contra! he
    have h₂ := Nat.mul_le_mul_right C he
    have h₃ := Nat.mul_lt_mul_of_pos_left (by omega : C < A+B+C-2) h₀
    omega
  have h₂ : n*(A+B-2) ≤ (B-n)*C := by
    rw [show A+B+C-2=A+B-2+C by omega, mul_add] at h₁
    rw [Nat.sub_mul]
    omega
  have h₃ := h₂.trans_lt (Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < B-n))
  rw [show (B-n)*(A*n)=n*(A*(B-n)) by ring] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  have hp : 2 ≤ B-n := by
    by_contra! ht
    rw [show B-n=1 by omega,mul_one] at h₄
    omega
  have h₅ : (A-1)*(B-n-1)+A+(B-n) = A*(B-n)+1 := by
    nlinarith only [show A-1+1=A by omega,congrArg ((A-1)*·) (show B-n-1+1=B-n by omega),
      congrArg (·*(B-n)) (show A-1+1=A by omega)]
  exact ⟨hp,by omega,by omega⟩

theorem choose_width (ha : 3 ≤ A) (hab : A ≤ B) (hc : C < A*n)
    (hd : A*n*(A+B+C-2) ≤ A*B*C) (hw : B < 2*n) :
    ∃ G : ℕ, 1 ≤ G ∧ G+1 < A ∧
      G*(A*B-A*n-A)+2*A ≤ A*n ∧ A*n ≤ (G+1)*(A*B-A*n-A)+A := by
  obtain ⟨hp,ht,hs⟩ := integral_bounds ha hab hc hd hw
  let K := B-n-1
  have hk : 0 < K := by unfold K; omega
  have he : A*B-A*n-A = A*K := by
    unfold K
    rw [Nat.mul_sub A (B-n) 1, Nat.mul_one, Nat.mul_sub]
  let G := (n-2)/K
  have hg : 1 ≤ G := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    unfold K
    omega
  have h₁ : G*K ≤ n-2 := Nat.div_mul_le_self _ _
  have h₂ : n-2 < (G+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (by unfold G; omega)
  have h₃ : G < A-1 := Nat.lt_of_mul_lt_mul_right (by
    change n ≤ (A-1)*K at hs
    omega : G*K < (A-1)*K)
  refine ⟨G,hg,by omega,?_,?_⟩
  · rw [he, show G*(A*K)+2*A=A*(G*K+2) by ring]
    exact Nat.mul_le_mul_left A (by omega)
  · rw [he, show (G+1)*(A*K)+A=A*((G+1)*K+1) by ring]
    exact Nat.mul_le_mul_left A (by omega)

end Window

theorem uniform_strip {A B C r : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (hbc : B ≤ C)
    (hcr : C < r) (hd : r*(A+B+C-2) ≤ A*B*C) (hdiv : A ∣ r) (hw : A*B < 2*r) :
    ∃ D : Net (Fin A), D.Valid B C r := by
  obtain ⟨n,rfl⟩ := hdiv
  have hn : B < 2*n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [show A*(2*n) = 2*(A*n) by ring]
    exact hw
  obtain ⟨G,hg,he,hl,hu⟩ := Window.choose_width ha hab hcr hd hn
  have ht : A ∣ A*n := ⟨n,rfl⟩
  exact periodic_strip ha hab hbc hcr hd hg he (dvd_mul_of_dvd_right ht _)
    hl hu (.inr ht) (.inr (.inl ht))

end RankCompetition.TR05.Jet.Terminal
