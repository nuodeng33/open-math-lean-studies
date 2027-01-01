import FermatLaneWitness

namespace FermatLane

theorem row_all (k : Fin 110) (h : Nat.gcd k.val 110 = 1) : Laws (height k.val) := by
  have r0 : ∀ i : Fin 110, height i.val 0 = 0 := by decide +kernel
  have r1 : ∀ i : Fin 110, Nat.gcd i.val 110 = 1 → height i.val 55 = 0 := by decide +kernel
  have r2 : ∀ i : Fin 110, Nat.gcd i.val 110 = 1 → ∀ j : Fin 54, pair (height i.val) (j.val+1) = 0 := by
    set_option maxHeartbeats 8000000 in decide +kernel
  have r3 : ∀ k : Fin 110, Nat.gcd k.val 110 = 1 → ∀ j : Fin 54,
      dist (height k.val) 2 (j.val+1) = 0 := by
    set_option maxHeartbeats 10000000 in decide +kernel
  have r4 : ∀ k : Fin 110, Nat.gcd k.val 110 = 1 → ∀ j : Fin 21,
      dist (height k.val) 5 (j.val+1) = 0 := by
    set_option maxHeartbeats 10000000 in decide +kernel
  have r5 : ∀ k : Fin 110, Nat.gcd k.val 110 = 1 → ∀ j : Fin 9,
      dist (height k.val) 11 (j.val+1) = 0 := by
    set_option maxHeartbeats 10000000 in decide +kernel
  refine ⟨r0 _,r1 k h,?_,?_⟩
  · rintro (_|a) ha hb
    · omega
    exact r2 k h ⟨a,by omega⟩
  · rintro p (_|a) hp h1 h2
    · omega
    rcases hp with rfl|rfl|rfl
    · exact r3 k h ⟨a,by omega⟩
    · exact r4 k h ⟨a,by omega⟩
    · exact r5 k h ⟨a,by omega⟩

theorem balanced_iff (x : Word) : Balanced x ↔ x ∈ enlarged := by
  refine ⟨balanced_enlarge, fun h k hk hg => ?_⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hper (j : ℕ) : height k (j%110) = height k j := by simp [height]
  have hy' := pairing_zero _ (row_all ⟨k,hk⟩ hg) hper hy
  rw [map_add, hy', map_smul, seed_balanced k hk hg, smul_zero, add_zero]

end FermatLane
