import KSFinalCcPeak

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

open Polynomial

def leaves (a : ℕ) : Word := (Finset.range (2^a)).val.map (node false a)
def crown (a : ℕ) := atom (node true 0 0)+leaves a+atom half

theorem leaf_live (a : ℕ) : ∀ x∈leaves a,live a x := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨le_rfl,Finset.mem_range.mp hj⟩

theorem crown_live (a : ℕ) : ∀ x∈crown a,live a x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h|h
  · rcases Multiset.mem_add.mp h with h|h
    · obtain rfl := Multiset.mem_singleton.mp h
      exact ⟨Nat.zero_le _,by simp⟩
    exact leaf_live a x h
  obtain rfl := Multiset.mem_singleton.mp h
  exact trivial

theorem crown_size (a : ℕ) : (crown a).card=2^a+2 := by
  simp only [crown,leaves,atom,Multiset.card_add,Multiset.card_singleton,Multiset.card_map,
    ← Finset.card_def,Finset.card_range]
  omega

theorem leaf_val (a : ℕ) : val a (leaves a)=(Dyadic.Fermat.norm a 0,0) := by
  have h : val a (leaves a) = ∑ j∈Finset.range (2^a), mark a (node false a j) := by
    rw [val,leaves,Multiset.map_map]
    rfl
  rw [h]
  apply Prod.ext
  · simp [Prod.fst_sum,mark,chargeP,Dyadic.Fermat.norm]
  simp [Prod.snd_sum,mark,chargeB]

theorem crown_makes (ha : 0<a) : Makes a (crown a) := by
  apply (exact_makes (crown_live a)).mpr
  rw [crown,val_add,val_add,val_atom,leaf_val,val_atom]
  apply Prod.ext
  · simp [mark,chargeP]
  simp [mark,chargeB,ha.ne,two_zero]

end CellCost
end
end KSFinal
