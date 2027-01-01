import FermatLaneSpan

namespace FermatLane

theorem seed_nonzero : seed ∉ base := by
  intro h
  have h0 : parity seed = 0 := unmarked_base h
  rw [seed_odd] at h0
  omega

theorem base_read {x : Word} (hx : Balanced x) :
    x ∈ base ↔ parity x = 0 := by
  refine ⟨fun h => unmarked_base h, fun h => ?_⟩
  rcases exact_word hx with hp|hp
  · exact hp
  · have ha : parity (x-seed) = 0 := unmarked_base hp
    have hb := seed_odd
    unfold parity at *
    rw [map_sub] at ha
    omega

theorem opposite_read {x : Word} (hx : Balanced x) :
    x - seed ∈ base ↔ parity x = 1 := by
  have hs := seed_odd
  have hstep : ∀ y ∈ base, parity y = 0 := fun _ h => unmarked_base h
  constructor
  · intro h
    have hz := hstep _ h
    unfold parity at *
    rw [map_sub] at hz
    omega
  · intro h
    rcases exact_word hx with hy|hy
    · have hh := hstep _ hy
      omega
    · exact hy

theorem subtract_bit {x : Word} (hx : Balanced x) :
    x - parity x • seed ∈ base := by
  have h : parity x = 0 ∨ parity x = 1 := by unfold parity; omega
  rcases h with he|he
  · rw [he, zero_smul, sub_zero]; exact (base_read hx).mpr he
  · rw [he, one_smul]; exact (opposite_read hx).mpr he

end FermatLane
