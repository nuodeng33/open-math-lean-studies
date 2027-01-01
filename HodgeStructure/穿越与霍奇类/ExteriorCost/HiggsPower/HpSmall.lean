import HpLarge

namespace HiggsPower

def sizes : List ℕ := [1,2,3,7,8,10,12,15,18,20,42]

def Test (d j : ℕ) : Prop := d ≤ 6*j ∧ 4*j ≤ d ∧ Nat.Coprime j d

instance (d j : ℕ) : Decidable (Test d j) := by unfold Test; infer_instance

set_option maxHeartbeats 650000 in
theorem base : ∀ d : Fin 48, d.val ∈ sizes ↔
             (0 < d.val ∧ ¬ ∃ j : Fin 12, Test d.val j.val) := by decide

theorem all (d : ℕ) : d ∈ sizes ↔ 0 < d ∧ ¬ Hole d := by
  by_cases h : d < 48
  · have r : d ∈ sizes ↔ 0 < d ∧ ¬ ∃ j : Fin 12, Test d j.val := base ⟨d,h⟩
    rw [r]
    have p : Hole d ↔ ∃ j : Fin 12, Test d j.val := by
      constructor
      · rintro ⟨j,a,b,c⟩
        exact ⟨⟨j,by omega⟩,a,b,c⟩
      · rintro ⟨j,a,b,c⟩
        exact ⟨j.val,a,b,c⟩
    rw [p]
  · have e := large d (by omega)
    have a : d ∉ sizes := by simp [sizes]; omega
    simp [a,e]

end HiggsPower
