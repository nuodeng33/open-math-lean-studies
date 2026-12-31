import SymSixTrace

namespace SymCost.ThreePerm
open Finset

def colours (L : ℕ) (p : ThreePerm) : ℤ :=
   ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L, if fixed p a b c then 1 else 0

theorem colourForm (L : ℕ) (p : ThreePerm) :
    colours L p =
     match p with
     | one => (L:ℤ)^3
     | swapAB | swapBC | swapAC => (L:ℤ)^2
     | left | right => L := by
  cases p <;> simp [colours,fixed,ite_and]
  all_goals ring

def blockProduct (L : ℕ) (p : ThreePerm) : ℤ :=
  colours L p * blockTrace p true * blockTrace p false

theorem blockProduct_eq (L : ℕ) (p : ThreePerm) : blockProduct L p = colours L p := by
  rw [blockProduct,blockSign,blockSign]
  cases p <;> simp [sign]

def sixfold (L : ℕ) := alternating (blockProduct L)
def twofold (L : ℕ) := blockProduct L one - blockProduct L swapAB

theorem sumFormula (L : ℕ) :
    sixfold L=(L:ℤ)^3-3*L^2+2*L ∧ twofold L=(L:ℤ)^3-L^2 := by
  simp only [sixfold,twofold,alternating,blockProduct_eq,colourForm]
  exact ⟨by ring,trivial⟩

theorem two_count (L : ℕ) : 2*(L.choose 2:ℤ)=(L:ℤ)^2-L := by
  cases L with
  | zero => decide
  | succ n =>
    have hu := Nat.two_mul_choose_two (n+1)
    rw [Nat.add_sub_cancel] at hu
    have he : 2*((n+1).choose 2:ℤ) = ((n:ℤ)+1)*n := by exact_mod_cast hu
    rw [he,Nat.cast_add,Nat.cast_one]
    ring

theorem three_count (L : ℕ) : 6*(L.choose 3:ℤ)=(L:ℤ)^3-3*L^2+2*L := by
  cases L with
  | zero => decide
  | succ n =>
    have he := Nat.add_one_mul_choose_eq n 2
    have hh : ((n:ℤ)+1)*(n.choose 2:ℤ)=((n+1).choose 3:ℤ)*3 := by exact_mod_cast he
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hh,congrArg (fun t : ℤ => ((n:ℤ)+1)*t) (two_count n)]

theorem numerator (L : ℕ) :
    sixfold L=6*(L.choose 3:ℤ) ∧ twofold L=2*(L:ℤ)*(L.choose 2:ℤ) := by
  obtain ⟨h₁,h₂⟩ := sumFormula L
  constructor
  · exact h₁.trans (three_count L).symm
  · linarith only [h₂,congrArg (fun t : ℤ => (L:ℤ)*t) (two_count L)]

end SymCost.ThreePerm
