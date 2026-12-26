module

public import TensorFrontiers.TR19.FourExact
public import TensorFrontiers.TR19.Xor.Four

/-! Exact XOR mass on 206 of the 210 ordered four-mode formats of sides two to
eight. The other four are excluded from this formula. The general root
algorithm still applies to them. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.Xor

def omitted : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5,5,5,5), (5,5,5,6), (5,5,5,7), (5,5,6,6)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem table {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 8) (h : (a,b,c,d) ∉ omitted) :
    tau ![a,b,c,d] = 1 / Real.sqrt (counts 4 ![a,b,c,d] 0 : ℝ) := by
  by_cases hh : (a,b,c,d) ∈ strictBoxes
  · simp only [strictBoxes,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hh
    rcases hh with ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩
    · rw [show counts 4 ![2,3,5,7] 0 = 29 by decide +kernel]
      simpa using FourMixed.two
    · rw [show counts 4 ![3,3,5,6] 0 = 41 by decide +kernel]
      simpa using FourMixed.paired_five
    · rw [show counts 4 ![3,3,5,7] 0 = 43 by decide +kernel]
      simpa using FourMixed.three
    · rw [show counts 4 ![3,3,6,6] 0 = 46 by decide +kernel]
      simpa using FourPfaffian.square
    · rw [show counts 4 ![3,3,6,7] 0 = 50 by decide +kernel]
      simpa using FourMixed.paired_six
    · exact (h (by decide)).elim
    · exact (h (by decide)).elim
    · exact (h (by decide)).elim
    · exact (h (by decide)).elim
    · rw [show counts 4 ![5,5,6,7] 0 = 134 by decide +kernel]
      simpa using FourMixed.quad
  have he := count_four ha hab hbc hcd hd
  simp only [hh,↓reduceIte] at he
  rw [he]
  exact exact_four ha hab hbc hcd hd hh

end TensorFrontiers.TR19.Xor
