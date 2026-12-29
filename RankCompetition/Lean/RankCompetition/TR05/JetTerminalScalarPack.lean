module

public import RankCompetition.TR05.JetTerminalScalarDegree

/-!
Packing the coefficients of a relation into one finitely supported sequence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Scalar

variable {N u k L : ℕ}

def code (u : ℕ) (z : Option (Fin (u-1)) × Fin N) : ℕ :=
  word (u:=u) z.1 (N-1-z.2.val)

theorem code_lt (hu : 1 ≤ u) (z : Option (Fin (u-1)) × Fin N) :
    code u z < N*u := by
  have hs := z.2.isLt
  exact (word_lt hu z.1 (N-1-z.2.val)).trans_le
    (Nat.mul_le_mul_right u (by omega))

theorem code_inj (hu : 1 ≤ u) : Function.Injective (code (N:=N) u) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  have he : word (u:=u) a (N-1-s.val) = word (u:=u) b (N-1-t.val) := h
  obtain ⟨rfl,hst⟩ := word_inj hu he
  obtain rfl : s = t := Fin.ext (by omega)
  rfl

def pack (N u : ℕ) (f : Index N u → ℝ) (n : ℕ) : ℝ :=
  ∑ z : Option (Fin (u-1)) × Fin N, if code u z = n then f (some z) else 0

theorem pack_value (hu : 1 ≤ u) (f : Index N u → ℝ) (z : Option (Fin (u-1)) × Fin N) :
    pack N u f (code u z) = f (some z) := by
  simp [pack,(code_inj (N:=N) hu).eq_iff]

theorem pack_zero (hu : 1 ≤ u) (f : Index N u → ℝ) (n : ℕ) (hn : N*u ≤ n) :
    pack N u f n = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  exact ite_eq_right ((code_lt hu z).trans_le hn).ne

/-- Separate the two potential contributions at a fixed observation. -/
theorem pack_split (f : Index N u → ℝ) (i n : ℕ) :
    (∑ z : Option (Fin (u-1)) × Fin N, f (some z) *
      ((if code u z = n then 1 else 0) +
       (if i+1 < u ∧ code u z = n+k then 1 else 0))) =
      pack N u f n + (if i+1 < u then pack N u f (n+k) else 0) := by
  by_cases h : i+1 < u <;> simp [h,pack,mul_add,mul_ite,Finset.sum_add_distrib]

end RankCompetition.TR05.Jet.Terminal.Scalar
