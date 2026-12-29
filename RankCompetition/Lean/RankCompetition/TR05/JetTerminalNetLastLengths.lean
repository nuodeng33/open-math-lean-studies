module

public import RankCompetition.TR05.JetTerminalNetLastWindow

/-!
When the sum of G+2 consecutive lengths is integral before rounding,
the terminal receiver is a predecessor in residue order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

def sizes (A r : ℕ) : Fin A → ℕ := Duo.load (r/A) r

variable (ha : 3 ≤ A) (r : ℕ)

include ha in
theorem total : (∑ i, sizes A r i) = r :=
  Duo.load_sum ha (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < A)).mp (by omega))

theorem single (i : Fin A) :
    A*sizes A r i+Duo.residue r i = r+Duo.residue r (Duo.turn ha i) :=
  Duo.step ha (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < A)).mp (by omega)) i

theorem near (i j : Fin A) : sizes A r i ≤ sizes A r j+1 := by
  have := Duo.load_cases (r/A) r i
  have := Duo.load_cases (r/A) r j
  unfold sizes
  omega

theorem uniform (h : A ∣ r) (i j : Fin A) : sizes A r i = sizes A r j := by
  simp only [sizes, Duo.load, Nat.mod_eq_zero_of_dvd h, Nat.not_lt_zero, ite_false]

theorem zero_digit (h : A ∣ r) (i : Fin A) : Duo.residue r i = 0 := by
  rw [Duo.residue, Nat.mod_eq_zero_of_dvd h, Nat.sub_zero]
  exact Nat.mod_eq_zero_of_dvd ⟨i.val, mul_comm _ _⟩

theorem telescoping (i : Fin A) (m : ℕ) :
    A*(∑ d ∈ range m, sizes A r (walk ha i d))+Duo.residue r i =
      m*r+Duo.residue r (walk ha i m) := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    have := single ha r (walk ha i m)
    rw [sum_range_succ, show walk ha i (m+1) = Duo.turn ha (walk ha i m) from rfl,
      mul_add, Nat.succ_mul]
    omega

theorem separate {m n x y : ℕ} (he : A*m+x = A*n+y) (hx : x < A) (hy : y < A) :
    m = n ∧ x = y := by
  have hh : m = n := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a:=A)
      rw [Nat.mul_succ]
      omega
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a:=A)
      rw [Nat.mul_succ]
      omega
  rw [hh] at he
  exact ⟨hh,by omega⟩

variable (hg : G+1 < A)

def route := packet ha hg (sizes A r)

theorem periodic (hr : (G+2)*r = A*R) (i : Fin A) :
    sizes A r i + sizes A r ((route ha r hg).f i) +
        (∑ j ∈ (route ha r hg).F i, sizes A r j) = R ∧
    A*sizes A r ((route ha r hg).f i)+Duo.residue r ((route ha r hg).f i) =
        r+Duo.residue r i := by
  have h := telescoping ha r i (G+2)
  rw [hr] at h
  obtain ⟨hs,he⟩ := separate h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  constructor
  · exact (window_sum ha hg (sizes A r) i).trans hs
  · rw [single ha r, route, last]
    exact congrArg (r+·) he.symm

end Window

end RankCompetition.TR05.Jet.Terminal
