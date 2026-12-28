module
public import Encoder

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
noncomputable section
def feasibleCard (s : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∃ T : Finset (Word s), ∃ ht : T.Nonempty, T.card=k ∧ sSup (cubeValues T ht)≤D
theorem feasible_all {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) : feasibleCard s D (2^s) :=
  ⟨univ,univ_nonempty,by simp [Fintype.card_pi],(univ_loss_zero hs).le.trans hD⟩
noncomputable def K (s : ℕ) (D : ℝ) (hs : 0<s) (hD : 0≤D) : ℕ := by
  classical
  exact Nat.find (show ∃ k, feasibleCard s D k from ⟨_,feasible_all hs hD⟩)
theorem K_attained {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) : feasibleCard s D (K s D hs hD) := by
  classical
  exact Nat.find_spec (show ∃ k, feasibleCard s D k from ⟨_,feasible_all hs hD⟩)
theorem K_min {s k : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) (h : feasibleCard s D k) : K s D hs hD ≤ k := by
  classical
  exact Nat.find_min' _ h
theorem K_positive {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) : 0<K s D hs hD := by
  obtain ⟨T,ht,hc,_⟩ := K_attained hs hD
  exact hc ▸ ht.card_pos
/-- WEIGHTED-CUBE (4): exact lower side, and the trivial upper side, for the least
menu cardinality. No assumption on attainment of this minimum is required. -/
theorem K_finite_bounds {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) :
    (2:ℝ)^s / (∑j∈range (⌊D*s⌋₊+1),s.choose j : ℕ) ≤ (K s D hs hD : ℝ) ∧ K s D hs hD ≤ 2^s := by
  obtain ⟨T,ht,hc,h⟩ := K_attained hs hD
  have e := sphere_cover_bound hs ht h
  rw [hc] at e
  have hv : 0 < ∑j∈range (⌊D*s⌋₊+1),s.choose j := by
    have := Finset.single_le_sum (s:=range (⌊D*s⌋₊+1)) (f:=fun j => s.choose j)
      (fun _ _ => Nat.zero_le _) (a:=0) (by simp)
    simp only [Nat.choose_zero_right] at this
    omega
  refine ⟨(div_le_iff₀ (Nat.cast_pos.mpr hv)).mpr ?_,K_min hs hD (feasible_all hs hD)⟩
  exact_mod_cast e
theorem K_zero_radius {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) (hr : ⌊D*s⌋₊=0) :
    K s D hs hD = 2^s := by
  obtain ⟨T,ht,hc,h⟩ := K_attained hs hD
  have eq := zero_radius_forces_univ hs ht h hr
  rw [← hc,eq]; simp [Fintype.card_pi]
end
end StructureCompetition.Angular.WeightedCube
