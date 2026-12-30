import Std

/-!
Exact integer optimization for KummerInput/183.
Here s+t=d+2 and the colength is s*t.
-/
namespace Jumping.Price

theorem lower (n d s t : Nat) (hd : n ≤ d) (hs : 2 ≤ s)
    (ht : s ≤ t) (eq : d+2 = s+t) : 2*n ≤ s*t := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [ha,hb,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem sharp (n d s t : Nat) (hd : n ≤ d) (hs : 2 ≤ s)
    (ht : s ≤ t) (eq : d+2 = s+t) : 2*n = s*t ↔ d = n ∧ s = 2 := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [ha,hb,Nat.add_mul,Nat.mul_add,Nat.mul_add] at e
    have hz : a*b = 0 := by omega
    rcases Nat.mul_eq_zero.mp hz with h|h <;> omega
  · rintro ⟨rfl,rfl⟩
    have : t = d := by omega
    rw [this]

theorem upper (n s t : Nat) (ht : s ≤ t) (eq : n+2 = s+t) :
    s*t ≤ (n+2)^2 / 4 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht
  have h : (n+2)^2 = 4*(s*t)+a*a := by
    rw [eq,ha]
    grind
  omega

theorem genericLower (n d s t : Nat) (hd : n ≤ d)
    (hs : n+1 ≤ 2*s) (ht : s ≤ t) (eq : d+2 = s+t) :
    (n+2)^2 / 4 ≤ s*t := by
  let a := (n+2)/2
  let b := n+2-a
  have h₁ : a ≤ s := by omega
  have h₂ : b ≤ t := by omega
  have h₃ : (n+2)^2 / 4 = a*b := by
    have h : n+2 = a+a ∨ n+2 = a+a+1 := by omega
    rcases h with h|h
    · have hb : b = a := by omega
      have hh : (n+2)^2 = 4*(a*b) := by rw [h,hb]; grind
      omega
    · have hb : b = a+1 := by omega
      have hh : (n+2)^2 = 4*(a*b)+1 := by rw [h,hb]; grind
      omega
  rw [h₃]
  exact Nat.mul_le_mul h₁ h₂

theorem truncation (n d s t : Nat) (hs : 2 ≤ s)
    (ht : s ≤ t) (eq : d+2 = s+t) (h : s*t ≤ (n+2)^2 / 4) :
    d ≤ (n+2)^2 / 8 := by
  have hh := lower d d s t (Nat.le_refl d) hs ht eq
  omega

theorem eight (d s t : Nat) (hd : 9 ≤ d) (hs : 2 ≤ s)
    (ht : s ≤ t) (eq : d+2 = s+t) (h : s*t < 24) :
    d ≤ 11 ∧ s = 2 := by
  have hh := lower d d s t (Nat.le_refl d) hs ht eq
  suffices s = 2 by omega
  by_cases hne : s = 2
  · exact hne
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3 ≤ s by omega)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 3 ≤ t by omega)
  rw [ha,hb,Nat.add_mul,Nat.mul_add,Nat.mul_add] at h
  omega

def sumSteps (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sumSteps r i + r (i+1)

theorem filtration (k : Nat) (r w : Nat → Nat)
    (gain : ∀ i, i < k → w i + r (i+1) ≤ w (i+1)) :
    w 0 + sumSteps r k ≤ w k := by
  induction k with
  | zero => simp [sumSteps]
  | succ i ih =>
    have h := ih (fun j hj => gain j (by omega))
    have hh := gain i (by omega)
    rw [sumSteps]
    omega

#print axioms lower
#print axioms sharp
#print axioms upper
#print axioms genericLower
#print axioms truncation
#print axioms eight
#print axioms filtration
end Jumping.Price
