import QuadricReadEnergy

namespace QuadricRead

def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mass f n + f n

def conic (b : List ℤ) (n : ℕ) : ℕ :=
  (b.map fun i => i.toNat - (2*n+1)).sum

theorem mass_step (f : ℕ → ℕ) (n : ℕ) :
    mass f (n+1) = f 0 + mass (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass,ih]; simp only [mass,add_assoc]

theorem account (d : ℕ) :
    (d-1) + (d-2)^2/4 = d^2/4 := by
  by_cases h : d ≤ 1
  · rcases (by omega : d=0 ∨ d=1) with h | h <;> simp [h]
  · have : d^2 = (d-2)^2 + 4*(d-1) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ d)
      rw [hj,show 2+j-2=j by omega,show 2+j-1=j+1 by omega]
      ring
    omega

theorem single_balance (n d : ℕ) :
    mass (fun i => d-(2*i+1)) n + (d-2*n)^2/4 = d^2/4 := by
  induction n generalizing d with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_step]
    have h : (fun i : ℕ => d - (2*(i+1)+1)) = (fun i => (d-2)-(2*i+1)) := by
      funext i; omega
    rw [h,show d-2*(n+1)=d-2-2*n by omega,add_assoc,ih]
    exact account d

theorem mass_add (f g : ℕ → ℕ) (n : ℕ) :
    mass (fun i => f i + g i) n = mass f n + mass g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,ih]; simp only [mass]; omega

theorem conic_bound (b : List ℤ) (n : ℕ) :
    mass (conic b) n ≤ energy b := by
  induction b with
  | nil =>
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [mass,show conic [] n = 0 by rfl,add_zero]; exact ih
  | cons i b ih =>
    rw [show conic (i::b) = (fun j => (i.toNat - (2*j+1)) + conic b j) by
      funext j; simp [conic],mass_add (fun j => i.toNat - (2*j+1)) (conic b),energy_add]
    have h := single_balance n i.toNat
    have he := Nat.pow_le_pow_left (by omega : i.toNat ≤ i.natAbs) 2
    omega

end QuadricRead
