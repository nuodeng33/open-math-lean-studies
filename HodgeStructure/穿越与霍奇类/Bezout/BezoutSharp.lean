import BezoutBuilt

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def nonzero (n L : ℤ) := ∃ a b c : ℤ, Relation n a b c ∧
  (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ |a|+|b|+|c| ≤ L

theorem firstAny {n : ℤ} (hn : 2 ≤ n) (L : ℤ) :
    nonzero n L ↔ 3 ≤ L := by
  constructor
  · rintro ⟨a,b,c,he,h0,hc⟩
    by_contra! hl
    have hz : a=0 ∨ b=0 ∨ c=0 := by
      by_contra! h
      have ha := abs_pos.mpr h.1
      have hb := abs_pos.mpr h.2.1
      have hd := abs_pos.mpr h.2.2
      omega
    have h := (firstPair hn L).mp ⟨a,b,c,⟨he,hz,hc⟩,h0⟩
    omega
  · intro h
    exact ⟨1,1,-1,by unfold Relation;ring,by decide,
      le_trans (by decide : |(1:ℤ)|+|1|+|-1| ≤ 3) h⟩

theorem threePrices {n : ℤ} (hn : 2 ≤ n) (L : ℤ) :
    (nonzero n L ↔ 3 ≤ L) ∧
    ((∃ a b c, shortPair n L a b c ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)) ↔ 2*n+1 ≤ L) ∧
    (Built n L 1 1 (-1) ↔ 3*n+2 ≤ L) :=
  ⟨firstAny hn L,firstPair hn L,targetBuilt hn L⟩

end
end IntegerAssembly
