import KSFinalRjOrder

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K : Type*} [Field K] {q e r D h : ℕ}

/-- A chain of `h` successive power covers. -/
def Cover {R : Type*} [CommRing R] (D : ℕ) : ℕ → R → Prop
  | 0, _ => True
  | j + 1, u => ∃ z : R, z ^ D = u ∧ Cover D j z

/-- A chain of `h` eliminations ending with one equation. -/
def Vertical {R : Type*} [CommRing R] (D : ℕ) : ℕ → R → Prop
  | 0, u => u ^ D = 0
  | j + 1, u => ∃ z : R, z = u ^ D ∧ Vertical D j z

theorem cover_iff {R : Type*} [CommRing R] (u : R) :
    Cover D h u ↔ ∃ z : R, z ^ (D ^ h) = u := by
  induction h generalizing u with
  | zero =>
    exact ⟨fun _ => ⟨u,by simp⟩,fun _ => trivial⟩
  | succ j ih =>
    rw [Cover,pow_succ]
    constructor
    · rintro ⟨a,ha,hc⟩
      obtain ⟨z,hz⟩ := (ih a).1 hc
      exact ⟨z,by rw [pow_mul,hz,ha]⟩
    · rintro ⟨z,hz⟩
      rw [pow_mul] at hz
      exact ⟨_,hz,(ih _).2 ⟨z,rfl⟩⟩

theorem vertical_iff {R : Type*} [CommRing R] (u : R) :
    Vertical D h u ↔ u ^ D ^ (h+1) = 0 := by
  induction h generalizing u with
  | zero => simp only [Vertical,zero_add,pow_one]
  | succ j ih =>
    rw [Vertical, pow_succ' D (j+1),pow_mul]
    constructor
    · rintro ⟨z,rfl,hz⟩
      exact (ih _).1 hz
    · exact fun hz => ⟨_,rfl,(ih _).2 hz⟩

end RamifiedJet
end
end KSFinal
