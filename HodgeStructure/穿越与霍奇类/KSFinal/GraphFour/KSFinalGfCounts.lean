import KSFinalGfPowers

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

namespace Counts

/-- Multiplicity of Sym^m in tensor degree d by the two-dimensional
Clebsch-Gordan recursion. -/
def mult : ℕ → ℕ → ℕ
  | 0,m => if m = 0 then 1 else 0
  | d+1,0 => mult d 1
  | d+1,m+1 => mult d m + mult d (m+2)

theorem criterion (d m : ℕ) :
    0 < mult d m ↔ m ≤ d ∧ m%2=d%2 := by
  induction d generalizing m with
  | zero =>
    rw [mult]
    split <;> omega
  | succ d ih =>
    cases m with
    | zero => rw [mult,ih 1]; omega
    | succ m =>
      rw [mult]
      have a := ih m
      have b := ih (m+2)
      omega

theorem first (d : ℕ) : mult d d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := criterion d (d+2)
    rw [mult,ih]
    omega

theorem fourth : mult 4 0 = 2 ∧ mult 4 2 = 3 ∧ mult 4 4 = 1 := by decide

variable {V : Type*} [Fintype V]

def copies (d m : V → ℕ) := ∏ v, mult (d v) (m v)

theorem supported (d m : V → ℕ) :
    0 < copies d m ↔ ∀ v, m v ≤ d v ∧ m v % 2 = d v % 2 := by
  unfold copies
  constructor
  · intro h v
    by_contra u
    have zero : mult (d v) (m v) = 0 := Nat.eq_zero_of_not_pos
      (fun a => u ((criterion _ _).mp a))
    rw [prod_eq_zero (mem_univ v) zero] at h
    omega
  intro h
  exact prod_pos fun v _ => (criterion _ _).mpr (h v)

theorem tensor_support (d m : V → ℕ) :
    0 < copies d m ↔ ∀ n, 0 < copies m n → 0 < copies d n := by
  constructor
  · intro h n hn
    apply (supported _ _).mpr
    intro v
    obtain ⟨l,e⟩ := (supported d m).mp h v
    obtain ⟨q,f⟩ := (supported m n).mp hn v
    exact ⟨q.trans l,f.trans e⟩
  exact fun h => h m ((supported m m).mpr (fun _ => ⟨le_rfl,rfl⟩))

/-- Enough multiplicity for the entire tensor. One can reserve m of
the slots and contract the rest in pairs. -/
theorem monotone (d m : V → ℕ) (h : 0 < copies d m) (n : V → ℕ) :
    copies m n ≤ copies d n := by
  have two (r q : ℕ) : mult r q ≤ mult (r+2) q := by
    cases q with
    | zero =>
      rw [mult,mult]
      omega
    | succ q =>
      rw [mult,show mult (r+1) (q+2) = mult r (q+1) + mult r (q+1+2) from rfl]
      omega
  apply prod_le_prod
  intro v _
  obtain ⟨l,e⟩ := (supported d m).mp h v
  have ex : ∃ k, d v = m v + 2*k := ⟨(d v - m v)/2,by omega⟩
  obtain ⟨k,eq⟩ := ex
  rw [eq]
  clear eq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact ih.trans (two _ _)

end Counts

end GraphFour
end KSFinal
