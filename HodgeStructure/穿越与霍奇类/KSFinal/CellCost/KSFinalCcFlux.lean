import KSFinalCcCut

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem parent_cost (e j r z : ℕ) (hj : j<2^e) (hz : z<2^r) (b : Bool) :
    charge e j (node b (r+1) z) + charge e j (node b (r+1) (z+2^r)) +
      charge e j half + charge e j (node (!b) r z) =
        if r=e ∧ z=j then multiplier b else 0 := by
  have hm : multiplier (!b) = -multiplier b := by cases b <;> rfl
  simp only [charge,hm,neg_neg,add_zero]
  rcases lt_trichotomy r e with he | he | he
  · have hl := children j z r hz
    have hp : 0<(2:ℕ)^r := by positivity
    rw [ite_eq_right (show ¬(r=e ∧ z=j) by omega)]
    by_cases h : j%2^r=z
    · rcases hl.mpr h with hw|hw
      · rw [ite_eq_left ⟨he,hw⟩,ite_eq_right (by omega),ite_eq_left ⟨he.le,h⟩,add_zero,neg_add_cancel]
      rw [ite_eq_right (by omega),ite_eq_left ⟨he,hw⟩,ite_eq_left ⟨he.le,h⟩,zero_add,neg_add_cancel]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero,add_zero]
  · subst r
    rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_add,zero_add,Nat.mod_eq_of_lt hj]
    simp [eq_comm]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero,add_zero]

theorem gate_flux (k i : Key a) (b : Bool) :
    flux k (gate i b) = multiplier b * delta i k := by
  rw [gate,cell,split,map_add,map_add,map_add,read_atom,read_atom,read_atom,read_atom,
    parent_cost _ _ _ _ k.2.isLt i.2.isLt]
  obtain ⟨⟨r,hr⟩,⟨z,hz⟩⟩ := i
  obtain ⟨⟨e,he⟩,⟨j,hj⟩⟩ := k
  dsimp [delta]
  by_cases h : r=e
  · subst r
    by_cases g : z=j
    · subst z
      simp
    have ne : (⟨⟨e,hr⟩,⟨z,hz⟩⟩ : Key a) ≠ ⟨⟨e,he⟩,⟨j,hj⟩⟩ :=
      fun ht => g (congrArg (fun u : Key a => u.2.val) ht)
    simp [ne,g]
  have ne : (⟨⟨r,hr⟩,⟨z,hz⟩⟩ : Key a) ≠ ⟨⟨e,he⟩,⟨j,hj⟩⟩ :=
    fun ht => h (congrArg (fun u : Key a => u.1.val) ht)
  simp [ne,h]

end CellCost
end
end KSFinal
