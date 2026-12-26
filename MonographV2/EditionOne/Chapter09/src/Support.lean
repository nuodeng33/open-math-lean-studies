module
public import HammingCover

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
variable {s : ℕ}
def signBit (b : Bool) : ℝ := if b then 1 else -1
def cutValue (z : Fin s → ℝ) (τ : Word s) : ℝ := ∑ i, z i * signBit (τ i)
theorem loss_complement (w : Fin s → ℝ) (σ τ : Word s) :
    2 * disagreement w σ τ = (∑i,w i) - cutValue (fun i => w i * signBit (σ i)) τ := by
  rw [disagreement,Finset.mul_sum,cutValue,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  cases σ i <;> cases τ i <;> simp [signBit] <;> ring

theorem exists_good_word_iff (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) (D : ℝ) :
    sSup (cubeValues T ht) ≤ D ↔ ∀ (σ : Word s) (w : Fin s → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i,w i)=1 → ∃ τ ∈ T, disagreement w σ τ ≤ D := by
  constructor
  · intro h σ w hn hsum
    obtain ⟨τ,hτ,e⟩ := Finset.exists_mem_eq_inf' ht (disagreement w σ)
    exact ⟨τ,hτ,e ▸ (le_csSup (cubeValues_bdd T ht) ⟨σ,w,hn,hsum,rfl⟩).trans h⟩
  · intro h
    have hs' : (0:ℝ)<s := by exact_mod_cast hs
    let w (i : Fin s) : ℝ := 1/s
    let σ (i : Fin s) : Bool := false
    apply csSup_le (s:=cubeValues T ht) ⟨T.inf' ht (disagreement w σ),⟨σ,w,fun _ => by dsimp [w]; positivity,by simp [w,div_eq_mul_inv,hs'.ne'],rfl⟩⟩
    rintro _ ⟨σ,w,hn,hsum,rfl⟩
    obtain ⟨τ,hτ,hD⟩ := h σ w hn hsum
    exact (inf'_le (f:=disagreement w σ) hτ).trans hD

/-- Original support-functional formulation for arbitrary real signed weights: exact
threshold equivalence (not merely a one-sided bound for equal coordinate weights). -/
theorem support_criterion (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) (D : ℝ) :
    sSup (cubeValues T ht) ≤ D ↔
      ∀ z : Fin s → ℝ, (∑ i,|z i|)=1 → ∃ τ ∈ T, 1-2*D ≤ cutValue z τ := by
  rw [exists_good_word_iff hs]
  constructor
  · intro h z hz
    let σ : Word s := fun i => decide (0 ≤ z i)
    let w : Fin s → ℝ := fun i => |z i|
    have hrec : (fun i => w i * signBit (σ i)) = z := by
      funext i; by_cases hi : 0 ≤ z i
      · simp [w,σ,signBit,hi,abs_of_nonneg hi]
      · simp [w,σ,signBit,hi,abs_of_neg (lt_of_not_ge hi)]
    obtain ⟨τ,hτ,htau⟩ := h σ w (fun i => abs_nonneg _) hz
    have e := loss_complement w σ τ
    change (∑ i,w i)=1 at hz
    rw [hrec,hz] at e
    exact ⟨τ,hτ,by linarith⟩
  · intro h σ w hn hsum
    let z (i : Fin s) := w i * signBit (σ i)
    have hnz : (∑ i,|z i|) = 1 := by
      convert hsum using 1
      apply Finset.sum_congr rfl; intro i _
      have hsign : |signBit (σ i)| = 1 := by cases σ i <;> norm_num [signBit]
      simp [z,abs_mul,hsign,abs_of_nonneg (hn i)]
    obtain ⟨τ,hτ,hcut⟩ := h z hnz
    have e := loss_complement w σ τ
    change 2 * disagreement w σ τ = _ - cutValue z τ at e
    rw [hsum] at e
    exact ⟨τ,hτ,by linarith⟩

theorem zero_radius_forces_univ (hs : 0<s) {T : Finset (Word s)} (ht : T.Nonempty) {D : ℝ}
    (hD : sSup (cubeValues T ht) ≤ D) (hr : ⌊D*s⌋₊ = 0) : T = univ := by
  apply eq_univ_of_forall; intro σ
  obtain ⟨τ,hτ,hh⟩ := exists_near_word hs ht hD σ
  rw [hr,Nat.le_zero,Finset.card_eq_zero] at hh
  have eq : σ = τ := by
    funext i; by_contra h
    have hi : i ∈ diffs σ τ := by simpa [diffs] using h
    simp [hh] at hi
  simpa [eq] using hτ

theorem univ_loss_zero (hs : 0<s) :
    sSup (cubeValues (univ : Finset (Word s)) univ_nonempty) = 0 := by
  apply le_antisymm
  · rw [exists_good_word_iff hs]
    intro σ w hw hsum
    exact ⟨σ,mem_univ _,by simp [disagreement]⟩
  · have hs' : (0:ℝ)<s := by exact_mod_cast hs
    let w (i : Fin s) : ℝ := 1/s
    let σ (i : Fin s) : Bool := false
    have hw : (univ : Finset (Word s)).inf' univ_nonempty (disagreement w σ) ∈
        cubeValues univ univ_nonempty := ⟨σ,w,fun _ => by dsimp [w]; positivity,
                by simp [w,div_eq_mul_inv,hs'.ne'],rfl⟩
    refine le_trans ?_ (le_csSup (cubeValues_bdd _ _) hw)
    apply Finset.le_inf'; intro τ hτ
    apply sum_nonneg; intro i _
    dsimp [w]; split <;> positivity

theorem zero_radius_exact (hs : 0<s) {T : Finset (Word s)} (ht : T.Nonempty) {D : ℝ}
    (hD : 0 ≤ D) (hr : ⌊D*s⌋₊=0) :
    sSup (cubeValues T ht) ≤ D ↔ T = univ := by
  refine ⟨fun h => zero_radius_forces_univ hs ht h hr,?_⟩
  rintro rfl
  simpa [univ_loss_zero hs] using hD
end StructureCompetition.Angular.WeightedCube
