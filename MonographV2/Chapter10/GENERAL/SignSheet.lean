import DifferenceCoord
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

def strictSign (b : Bool) (x : ℝ) : Prop := if b then 0<x else x<0

def prescribedScales (m : ℕ) (sg : ℕ → Bool) : ScaleSource m :=
  ⟨fun k => if k<2*m then if sg k then 1 else -1 else 1,
    fun k => by dsimp; by_cases h : k<2*m <;> cases hh : sg k <;> simp [h],
    fun k hk => by simp [not_lt.mpr hk]⟩

lemma prescribedScales_sign {m k : ℕ} (sg : ℕ → Bool) (hk : k<2*m) :
    strictSign (sg k) ((prescribedScales m sg).val k) := by
  unfold prescribedScales strictSign
  cases h : sg k <;> simp [hk,h]

/-- Actual raw sign chamber. Operand signs prescribed independently in the
scale factor; the canonical D_i top signs are raw half-difference coefficients.
No robust/local inverse assumption enters this definition. -/
def rawSignSheet (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) : Set (RawWeights m) :=
  {w | ∃ z : NormalizedSource m, ∃ s : ScaleSource m,
      w = gaugeRaw m s.val z.val ∧
      signPositive lsign (rawMap m z.val) ∧
      (∀ k<2*m, strictSign (sg k) (s.val k)) ∧
      (∀ j, 3≤j → j<m → strictSign (esg j) (eRaw m z.val j))}

lemma rawSignSheet_image_subset (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) :
    rawMap m '' rawSignSheet m lsign sg esg ⊆ rawSignImage m lsign := by
  rintro p ⟨w,⟨z,s,rfl,hlead,_,_⟩,rfl⟩
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [rawMap_gauge m s.val z.val s.property.1]
  exact hlead

def swapMask (m : ℕ) (z : NormalizedSource m) (esg : ℕ → Bool) (j : ℕ) : Bool :=
  if esg j then decide (eRaw m z.val j < 0) else decide (0 < eRaw m z.val j)

def shiftDirection (m : ℕ) (z : NormalizedSource m) (esg : ℕ → Bool) (j : ℕ) : ℝ :=
  if eRaw m z.val j = 0 then if esg j then 1 else -1 else 0

lemma eRaw_after_swap_shift {m j : ℕ} (hj : j<m) (z : NormalizedSource m) (esg : ℕ → Bool)
    (t : ℝ) (ht : 0<t) :
    let w := swapNormalized m (swapMask m z esg) z
    strictSign (esg j) (eRaw m (shiftNormalized m (fun k => t*shiftDirection m w esg k) w).val j) := by
  dsimp
  rw [eRaw_shift hj]
  have he := eRaw_swap hj (swapMask m z esg) z
  unfold shiftDirection
  rw [he]
  unfold swapMask strictSign
  cases h : esg j <;> simp only [Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq]
  · split
    · rename_i hp
      have hn : -eRaw m z.val j ≠ 0 := by linarith
      simp [hn]; linarith
    · rename_i hp
      by_cases hz : eRaw m z.val j=0
      · simp [hz]; linarith
      · simp [hz]; exact lt_of_le_of_ne (le_of_not_gt hp) hz
  · split
    · rename_i hp
      have hn : -eRaw m z.val j ≠ 0 := by linarith
      simp [hn]; linarith
    · rename_i hp
      by_cases hz : eRaw m z.val j=0
      · simp [hz]; linarith
      · simp [hz]; exact lt_of_le_of_ne (le_of_not_gt hp) (Ne.symm hz)

/-- §7 sign-image theorem: every individual complete full-degree sign sheet
has the same closed output as its leading-coefficient sign. Proof operates
in the original padded raw coordinates; no bounded lift of any output limit. -/
theorem rawSignSheet_closed_image (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) :
    closure (rawMap m '' rawSignSheet m lsign sg esg) = rawSignClosed m lsign := by
  apply Subset.antisymm (closure_mono (rawSignSheet_image_subset m lsign sg esg))
  apply closure_minimal _ isClosed_closure
  rintro p ⟨⟨w,rfl⟩,hwlead⟩
  have hwf : w ∈ fullDegree m := by
    change rawMap m w (Fin.last (2^m)) ≠ 0
    unfold signPositive at hwlead
    cases lsign <;> simp at hwlead <;> linarith
  let z := (rawNormalizationHomeo m ⟨w,hwf⟩).1
  have hz : rawMap m z.val = rawMap m w := rawNormalization_output_eq m _
  let v := swapNormalized m (swapMask m z esg) z
  have hv : rawMap m v.val = rawMap m w := (rawMap_swap m _ _).trans hz
  let s := prescribedScales m sg
  let f : ℝ → Coeff (2^m) := fun t =>
    rawMap m (shiftNormalized m (fun j => t*shiftDirection m v esg j) v).val
  have hfc : Continuous f := (continuous_rawMap m).comp
    (continuous_subtypeVal.comp (continuous_shift m (shiftDirection m v esg) v))
  have hf0 : f 0 = rawMap m w := by
    unfold f
    have h : (fun j => 0 * shiftDirection m v esg j) = fun _ => (0:ℝ) := by funext j; simp
    rw [h,shift_zero]
    exact hv
  have hpos : ∀ t ∈ Ioi (0:ℝ), f t ∈ rawMap m '' rawSignSheet m lsign sg esg := by
    intro t ht
    let u := shiftNormalized m (fun j => t*shiftDirection m v esg j) v
    refine ⟨gaugeRaw m s.val u.val,⟨u,s,rfl,?_,?_,?_⟩,?_⟩
    · unfold signPositive at *
      change (if lsign then 0 < rawMap m u.val (Fin.last (2^m)) else rawMap m u.val (Fin.last (2^m)) < 0)
      rw [shiftNormalized_top]
      rw [hv]
      exact hwlead
    · exact fun k hk => prescribedScales_sign sg hk
    · intro j _ hj
      exact eRaw_after_swap_shift hj z esg t ht
    · exact rawMap_gauge m s.val u.val s.property.1
  have h0 : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi (0:ℝ)]; exact mem_Ici.mpr le_rfl
  have hmem : f 0 ∈ closure (f '' Ioi (0:ℝ)) := image_closure_subset_closure_image hfc (mem_image_of_mem _ h0)
  rw [hf0] at hmem
  have hsub : f '' Ioi (0:ℝ) ⊆ rawMap m '' rawSignSheet m lsign sg esg := by
    rintro _ ⟨t,ht,rfl⟩
    exact hpos t ht
  exact closure_mono hsub hmem

/-- Any dense actual good cell within its complete sign sheet inherits the exact
closed output, regardless of perturbation limits outside the good cell. -/
theorem dense_cell_closed_image (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool)
    (G : Set (RawWeights m)) (hG : G ⊆ rawSignSheet m lsign sg esg)
    (hd : rawSignSheet m lsign sg esg ⊆ closure G) :
    closure (rawMap m '' G) = rawSignClosed m lsign := by
  rw [←rawSignSheet_closed_image m lsign sg esg]
  apply Subset.antisymm (closure_mono (image_mono hG))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨z,hz,rfl⟩
  exact image_closure_subset_closure_image (continuous_rawMap m) (mem_image_of_mem _ (hd hz))

end
end MF01.General
