import FermatLaneMark

namespace FermatLane

theorem seed_balanced : Balanced seed := by
  intro k hk hg
  rw [seed_eval]
  have h : alpha (height k) = 0 := by
    have g : ∀ i : Fin 110, Nat.gcd i.val 110 = 1 → alpha (height i.val) = 0 := by
      decide +kernel
    exact g ⟨k,hk⟩ hg
  have hper (j : ℕ) : height k (j%110) = height k j := by simp only [height,Nat.mod_mod]
  simpa only [evaluate_at,hper] using h

theorem subtract_iff {x : Word} (hx : Balanced x) (m : ℤ) :
    x - m • seed ∈ base ↔ parity x = m%2 := by
  constructor
  · intro h
    have ha : parity (x - m • seed) = 0 := unmarked_base h
    have hb := seed_odd
    unfold parity at *
    rw [map_sub, map_smul, smul_eq_mul] at ha
    have hp := Int.mul_emod m (evaluate flag seed) 2
    rw [hb] at hp
    omega
  · intro e
    have h := subtract_bit hx
    rw [e] at h
    have a := base.sub_mem h (modulo m)
    rw [show x - m • seed =
      x - (m%2) • seed - (m • seed - (m%2) • seed) by abel]
    exact a

theorem minimum {x : Word} (hx : Balanced x) :
    IsLeast {m : ℕ | x - (m:ℤ) • seed ∈ base} (parity x).toNat := by
  constructor
  · exact (subtract_iff hx _).mpr (by unfold parity; omega)
  · intro m hm
    have e := (subtract_iff hx _).mp hm
    omega

end FermatLane
