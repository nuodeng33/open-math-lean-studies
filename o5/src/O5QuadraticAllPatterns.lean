module

public import O5QuadraticRealization

@[expose] public section

/-! The empty-key witness also has nonzero centered logits. Combining it
with the nonempty witnesses gives the strict static pattern lemma in §4
for all subsets and the single stated threshold range. -/
open Finset MAIS.Decay MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G] [Fintype I]

def emptyReadout (c : G) : ℝ := spike c - 1/(Fintype.card G : ℝ)

theorem emptyReadout_mean_zero : ∑ c : G, emptyReadout c = 0 := by
  unfold emptyReadout
  rw [Finset.sum_sub_distrib]
  simp [spike,Finset.sum_const,nsmul_eq_mul]

theorem emptyReadout_nonzero_at_one : 0 < emptyReadout (1:G) := by
  have hG : 1 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.one_lt_card
  unfold emptyReadout spike
  simp only [ite_true]
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hG)

def emptyTable (G : Type) [Group G] [Fintype G] [DecidableEq G] : LogitTable G :=
  fun _ _ c => emptyReadout c

omit [Nontrivial G] in
theorem emptyTable_pairing (i : Species G) : characterPairing (emptyTable G) i.val = 0 := by
  have hZero (b c : G) : (∑ a, star (i.val (a*b*c⁻¹))) = 0 := by
    rw [← star_sum]
    have H : (∑ a, i.val (a*b*c⁻¹)) = ∑ a, i.val a :=
      Fintype.sum_equiv (Equiv.mulRight (b*c⁻¹)) _ _ (fun _ => by simp [mul_assoc])
    rw [H,sum_species_zero,star_zero]
  unfold characterPairing emptyTable
  rw [Finset.sum_comm]
  have h (b : G) :
      ∑ a, ∑ c, (emptyReadout c : ℂ) * star (i.val (a*b*c⁻¹)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hZero,mul_zero,Finset.sum_const_zero]
  change (∑ b, ∑ a, ∑ c, (emptyReadout c : ℂ) * star (i.val (a*b*c⁻¹))) / _ = 0
  simp only [h,Finset.sum_const_zero,zero_div]

def constInput [DecidableEq I] (i₀ : I) : Params I G :=
  (fun i _ => if i=i₀ then 1 else 0, 0, fun i c => if i=i₀ then emptyReadout c else 0)

theorem centered_constInput [DecidableEq I] (i₀ : I) :
    quadraticCentered (constInput (G:=G) i₀) = emptyTable G := by
  have h (a b c : G) : quadraticLogits (constInput i₀) a b c = emptyReadout c := by
    unfold quadraticLogits
    rw [Finset.sum_eq_single i₀]
    · simp [constInput]
    · intro i _ hi
      simp [constInput,hi]
    · simp
  have hm (a b : G) : mean (quadraticLogits (constInput i₀) a b) = 0 := by
    simp only [mean,h,emptyReadout_mean_zero,zero_div]
  funext a b c
  simp [quadraticCentered,center,hm,h,emptyTable]

theorem quadratic_strict_witnesses [Nonempty I] (S : Finset (Key G))
    {ε : ℝ} (hε : 0 < ε) (hc : ε < quadraticCutoff G) :
    ∃ p : Params I G,
      quadraticCentered p ≠ 0 ∧
      (∀ k ∈ S, ε < spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (quadraticCentered p) k) ∧
      ∀ k ∉ S, spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (quadraticCentered p) k < ε := by
  classical
  let i₀ : I := Classical.choice inferInstance
  by_cases hS : S.Nonempty
  · obtain ⟨hn,hp,hm⟩ := quadratic_witness_strict S hS hε hc
    refine ⟨quadraticSpikes i₀ S, ?_⟩
    rw [centered_quadratic_spikes]
    exact ⟨hn,hp,fun k hk => (hm k hk).trans_lt hε⟩
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hEmpty]
    refine ⟨constInput i₀,?_⟩
    rw [centered_constInput]
    refine ⟨?_, by simp, ?_⟩
    · intro h
      have hh := congrFun (congrFun (congrFun h 1) 1) 1
      exact (emptyReadout_nonzero_at_one (G:=G)).ne' hh
    · intro k _
      simpa [spectralWeight,classWeight,emptyTable_pairing] using hε

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_strict_witnesses
