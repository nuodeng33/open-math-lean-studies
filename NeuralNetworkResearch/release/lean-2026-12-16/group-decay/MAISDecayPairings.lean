import MAISDecayMusic

/-! Exact pairings of the three component scores, valid against every
complex irreducible character of S₅. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section

def pair01 : TwoSet := ⟨{0,1},by decide⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem pair_mark : ∀ s ∈ permutations, marked true s ↔ s • pair01 = pair01 := by decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem pair_trans : ∀ y : TwoSet, ∃ s ∈ permutations, s • pair01 = y := by decide

open private MAIS.Decay.char_orth from MAISDecayCharacters
open scoped Classical

theorem pairing_sum {X : Type} (T : Finset X) (u : X → S5 → ℝ) (χ : S5 → ℂ) :
    pairing (fun s => ∑ x ∈ T, u x s) χ = ∑ x ∈ T, pairing (u x) χ := by
  simp only [pairing,charPair,Complex.ofReal_sum,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem point_pairing (I : Finset (Fin 5)) (t : ℝ)
    {χ : S5 → ℂ} (hc : χ ∈ irreducibles S5) :
    pairing (pointScore I t) χ = t * ((I.card:ℂ) * ((if standard = χ then 1 else 0) / 5)) := by
  have hs : pointScore I t = fun s => t * ∑ i ∈ I, marker i s := by
    funext s
    have he (i : Fin 5) : marker i s = (if s i = i then 1 else 0) - 1/5 := by
      change (if s i = i then (1:ℝ) else 0) - 1 / (Fintype.card (Fin 5) : ℝ) = _
      simp
    simp only [pointScore,fixedCount,he,Finset.sum_sub_distrib,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  have hm (i : Fin 5) : pairing (marker i) χ =
      (if standard = χ then 1 else 0) / 5 := by
    have ht (j : Fin 5) : ∃ s : S5, s • i = j := ⟨Equiv.swap i j, Equiv.swap_apply_left _ _⟩
    rw [marker_share i ht hc]
    change charPair standard χ / _ = _
    rw [show charPair standard χ = _ from MAIS.Decay.char_orth residual_irreducible.1 hc]
    norm_num
  rw [hs,pairing_smul,pairing_sum I marker]
  simp only [hm,Finset.sum_const,nsmul_eq_mul]

theorem parity_pairing (b : ℝ) {χ : S5 → ℂ} (hc : χ ∈ irreducibles S5) :
    pairing (parityScore b) χ = (b:ℂ) / 2 * (if signs = χ then 1 else 0) := by
  have he : parityScore b = fun s => b/2 * sgn s := by
    funext s
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;>
      norm_num [sgn,parityScore,even,h] <;> ring
  rw [he,pairing_smul]
  have hs : pairing sgn χ = (if signs = χ then 1 else 0) :=
    MAIS.Decay.char_orth sgn_ok.simple hc
  rw [hs]
  push_cast
  rfl

theorem tilt_pairing (p : Bool) {χ : S5 → ℂ} (hc : χ ∈ irreducibles S5) :
    pairing (tiltScore p) χ =
      (Real.log (boost p) : ℂ) *
        (((if standard = χ then 1 else 0) + (if p ∧ pairResidual = χ then 1 else 0)) /
          (idx p:ℂ)) + Real.log 49 / 2 * (if signs = χ then 1 else 0) := by
  unfold tiltScore
  rw [pairing_add _ (parityScore _),pairing_smul,parity_pairing _ hc]
  congr 2
  cases p
  · have hs : (fun s : S5 => (if marked false s then (1:ℝ) else 0) - 1 / idx false) =
        marker (0:Fin 5) := by
      funext s
      unfold marker
      change _ = (if s 0 = 0 then (1:ℝ) else 0) - _
      norm_num [marked,idx]
    rw [hs,marker_share _ (fun j => ⟨Equiv.swap 0 j,Equiv.swap_apply_left _ _⟩) hc]
    change charPair standard χ / _ = _
    rw [show charPair standard χ = _ from MAIS.Decay.char_orth residual_irreducible.1 hc]
    norm_num [idx]
  · have hs : (fun s : S5 => (if marked true s then (1:ℝ) else 0) - 1 / idx true) =
        marker pair01 := by
      funext s
      have he := pair_mark s (by rw [permutations_eq_univ];exact Finset.mem_univ _)
      norm_num [marker,he,idx,orbit_certificates.1]
    have ht (y : TwoSet) : ∃ s : S5, s • pair01 = y := by
      obtain ⟨s,_,he⟩ := pair_trans y
      exact ⟨s,he⟩
    rw [hs,marker_share _ ht hc]
    have h : (permFD TwoSet).character - 1 = standard + pairResidual := by
      unfold standard pairResidual pairChar
      abel
    rw [h]
    have ha : charPair (standard + pairResidual) χ =
        charPair standard χ + charPair pairResidual χ := by
      simp only [charPair,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
    rw [ha,show charPair standard χ = _ from MAIS.Decay.char_orth residual_irreducible.1 hc,
      show charPair pairResidual χ = _ from MAIS.Decay.char_orth residual_irreducible.2 hc]
    norm_num [idx,orbit_certificates.1]

#print axioms point_pairing
#print axioms parity_pairing
#print axioms tilt_pairing
end
end MAIS.CosetSelection
