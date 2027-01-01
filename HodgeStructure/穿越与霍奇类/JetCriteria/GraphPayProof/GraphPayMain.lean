import GraphPayDetect

namespace GraphPay

variable {X Y : Type*} (A : Skeleton X) (B : Skeleton Y)

theorem canon_grade {F : Y → X → ℤ} (hf : Sized A B 0 F) :
    Sized A B 0 (normal A B F) := by
  intro j i h
  apply hf
  intro e
  exact h (by simp [normal,e])

theorem canon_chain {F : Y → X → ℤ} (cf : Chain A B F) :
    Chain A B (normal A B F) := by
  intro j i
  rw [← simultaneous A B cf j i, ← simultaneous A B cf (B.mate j) (A.mate i)]
  have hs : A.wt i * A.wt (A.mate i) = 0 := by
    by_cases h : A.wt i = 0
    · rw [h, zero_mul]
    · rw [A.other i h, mul_zero]
  have ht : B.wt j * B.wt (B.mate j) = 0 := by
    by_cases h : B.wt j = 0
    · rw [h, zero_mul]
    · rw [B.other j h, mul_zero]
  unfold change
  rw [A.twice i, B.twice j]
  have h₁ := congrArg (fun y => y * pick A B F (B.mate j) i) ht
  have h₂ := congrArg (fun y => y * pick A B F (B.mate j) i) hs
  have h₃ := cf j i
  linarith

theorem bounded {F : Y → X → ℤ} (j : Y) (i : X) :
    (modAt A B j i = 0 ∧ normal A B F j i = F j i) ∨
      (0 ≤ normal A B F j i ∧ normal A B F j i < modAt A B j i) := by
  by_cases h : modAt A B j i = 0
  · left
    exact ⟨h, by simp [normal,h]⟩
  · right
    have h₀ : 0 ≤ modAt A B j i := Int.natCast_nonneg _
    exact ⟨Int.emod_nonneg _ h, Int.emod_lt_of_pos _ (lt_of_le_of_ne h₀ (Ne.symm h))⟩

/-- One integral homotopy attains all entrywise least nonnegative residues.
Integral coefficients plus one selected modulus per position detect equality. -/
theorem smith_transfer {F G : Y → X → ℤ} (hf : Sized A B 0 F) (hg : Sized A B 0 G)
    (cf : Chain A B F) (cg : Chain A B G) :
    (Sized A B 0 (normal A B F) ∧ Chain A B (normal A B F) ∧
     homotopic A B F (normal A B F)) ∧
    (∀ j i, (modAt A B j i = 0 ∧ normal A B F j i = F j i) ∨
             (0 ≤ normal A B F j i ∧ normal A B F j i < modAt A B j i)) ∧
    (homotopic A B F G ↔ allCoefficients A B F G) ∧
    (allCoefficients A B F G ↔ onGenerators A B F G) ∧
    (onGenerators A B F G ↔ normal A B F = normal A B G) := by
  have h₁ := @observe X Y A B F G
  have h₂ := @select_one X Y A B F G
  have h₃ := @detect X Y A B F G
  have h₄ := recover A B hf hg cf cg
  exact ⟨⟨canon_grade A B hf, canon_chain A B cf,
    ⟨pick A B F, degree_one A B hf, simultaneous A B cf⟩⟩, bounded A B,
    ⟨h₁, fun h => h₄ (h₃ (h₂ h))⟩, ⟨h₂, fun h => h₁ (h₄ (h₃ h))⟩,
    ⟨h₃, fun h => h₂ (h₁ (h₄ h))⟩⟩

end GraphPay
