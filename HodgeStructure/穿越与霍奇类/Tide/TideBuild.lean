import TideRelation

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem spot_whole (i : ZMod n) (z : ℚ) (hz : z=1 ∨ z= -1) :
    integral (spot i z) := by
  intro j
  unfold spot
  split
  · rcases hz with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  exact whole_nul

omit [NeZero n] in
theorem full_inputs {x : Vec n} (hx : integral x) (p c : ℕ) :
    integral (weight p x) ∧ integral (-pressure p c x) := by
  have hw : integral (weight p x) := fun i =>
    whole_mul p (whole_add (whole_mul p (hx i)) (whole_sub (hx (i+2)) (hx (i+ -2))))
  refine ⟨hw,fun i => ?_⟩
  have ht : whole (lap x i) := by
    have h2 := whole_mul 2 (hx i)
    rw [Nat.cast_ofNat] at h2
    exact whole_sub (whole_add (hx (i+1)) (hx (i+ -1))) h2
  have hm := whole_sub whole_nul (whole_add ht (whole_mul c (hw i)))
  rw [zero_sub] at hm
  exact hm

theorem budget_probe {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c)
    (hn : 5 ≤ n) {u v w : Vec n} (he : probe p c u v w) :
    relation p c u v w ∧ integral u ∧ integral v ∧ integral w ∧
    length u v w = limit p c ∧ u ≠ w := by
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := he
  have hq : integral x := by
    obtain ⟨i,z,hz,rfl⟩ := spot_atom hx
    exact spot_whole i _ hz
  obtain ⟨hu,hv⟩ := full_inputs hq p c
  have hp3 : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have hc2 : 2 ≤ (c:ℚ) := by exact_mod_cast hc
  have hw := mass_weight hn hp3 hx
  refine ⟨plain p c x,hu,hv,fun _ => whole_nul,?_,?_⟩
  · have hh : ∀ y : Vec n, size (-y)=size y := by intro y; simp [size]
    rw [length,hw,hh,mass_pressure hn hp3 hc2 hx,show size (0:Vec n) = 0 by simp [size],limit]
    ring
  · intro he
    rw [he,show size (0:Vec n) = 0 by simp [size]] at hw
    nlinarith

end
end ShortLevel
