import FermatLaneHalf

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

variable {v : ℕ → A} (h : Laws v)
include h

theorem twice_seed : alpha v + alpha v = 0 := by
  calc
    _ = - (-v 2 + v 10 + v 20 - v 24 + v 42 - v 46)
        + (-v 4 + v 18 + v 20 - v 26 + v 40 - v 48)
        - (-v 6 + v 16 - v 28 + v 30 + v 38 - v 50)
        - (-v 8 + v 14 - v 30 + v 36 + v 40 - v 52)
        - (-v 10 + v 12 - v 32 + v 34 + v 50 - v 54)
        - (-v 2 + v 8 - v 12 + v 18 + v 28 - v 32 + v 38 - v 42 + v 48 - v 52)
        - (-v 4 + v 6 - v 14 + v 16 - v 24 + v 26 - v 34 + v 36 + v 46 - v 54) := by
          rw [normalized h]
          abel
    _ = 0 := by rw [rel_5_2 h, rel_5_4 h, rel_5_6 h, rel_5_8 h, rel_5_10 h, rel_11_2 h, rel_11_4 h]; simp

theorem close_low (ha : alpha v = 0) (z : ∀ i : Fin 20, v (col i) = 0) :
    v 2 = 0 ∧ v 4 = 0 ∧ v 6 = 0 ∧ v 8 = 0 ∧ v 10 = 0 ∧ v 12 = 0 ∧ v 14 = 0 := by
  have h2 : v 2 = 0 := by
    have r := ha
    rw [normalized h] at r
    rw [show v 16 = 0 from z ⟨0,by decide⟩,
        show v 24 = 0 from z ⟨4,by decide⟩,
        show v 26 = 0 from z ⟨5,by decide⟩,
        show v 32 = 0 from z ⟨8,by decide⟩,
        show v 36 = 0 from z ⟨10,by decide⟩,
        show v 38 = 0 from z ⟨11,by decide⟩,
        show v 48 = 0 from z ⟨16,by decide⟩,
        show v 52 = 0 from z ⟨18,by decide⟩,
        show v 54 = 0 from z ⟨19,by decide⟩] at r
    simpa using r
  have h10 : v 10 = 0 := by
    have r := (rel_5_2 h)
    rw [h2,
        show v 20 = 0 from z ⟨2,by decide⟩,
        show v 24 = 0 from z ⟨4,by decide⟩,
        show v 42 = 0 from z ⟨13,by decide⟩,
        show v 46 = 0 from z ⟨15,by decide⟩] at r
    simpa using r
  have h12 : v 12 = 0 := by
    have r := (rel_5_10 h)
    rw [h10,
        show v 32 = 0 from z ⟨8,by decide⟩,
        show v 34 = 0 from z ⟨9,by decide⟩,
        show v 50 = 0 from z ⟨17,by decide⟩,
        show v 54 = 0 from z ⟨19,by decide⟩] at r
    simpa using r
  have h8 : v 8 = 0 := by
    have r := (rel_11_2 h)
    rw [h2,
        h12,
        show v 18 = 0 from z ⟨1,by decide⟩,
        show v 28 = 0 from z ⟨6,by decide⟩,
        show v 32 = 0 from z ⟨8,by decide⟩,
        show v 38 = 0 from z ⟨11,by decide⟩,
        show v 42 = 0 from z ⟨13,by decide⟩,
        show v 48 = 0 from z ⟨16,by decide⟩,
        show v 52 = 0 from z ⟨18,by decide⟩] at r
    simpa using r
  have h14 : v 14 = 0 := by
    have r := (rel_5_8 h)
    rw [h8,
        show v 30 = 0 from z ⟨7,by decide⟩,
        show v 36 = 0 from z ⟨10,by decide⟩,
        show v 40 = 0 from z ⟨12,by decide⟩,
        show v 52 = 0 from z ⟨18,by decide⟩] at r
    simpa using r
  have h6 : v 6 = 0 := by
    have r := (rel_5_6 h)
    rw [show v 16 = 0 from z ⟨0,by decide⟩,
        show v 28 = 0 from z ⟨6,by decide⟩,
        show v 30 = 0 from z ⟨7,by decide⟩,
        show v 38 = 0 from z ⟨11,by decide⟩,
        show v 50 = 0 from z ⟨17,by decide⟩] at r
    simpa using r
  have h4 : v 4 = 0 := by
    have r := (rel_5_4 h)
    rw [show v 18 = 0 from z ⟨1,by decide⟩,
        show v 20 = 0 from z ⟨2,by decide⟩,
        show v 26 = 0 from z ⟨5,by decide⟩,
        show v 40 = 0 from z ⟨12,by decide⟩,
        show v 48 = 0 from z ⟨16,by decide⟩] at r
    simpa using r
  exact ⟨h2,h4,h6,h8,h10,h12,h14⟩

end FermatLane
