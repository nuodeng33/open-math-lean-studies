import ActualSheet
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section
abbrev SignPattern (m : ℕ) := Bool × (Fin (2*m) → Bool) × (Fin m → Bool)
def extendSign {n : ℕ} (s : Fin n → Bool) (k : ℕ) : Bool :=
  if h:k<n then s ⟨k,h⟩ else true
def patternSheet (m : ℕ) (p : SignPattern m) : Set (RawWeights m) :=
  rawSignSheet m p.1 (extendSign p.2.1) (extendSign p.2.2)
def signOf (x : ℝ) : Bool := decide (0<x)
lemma signOf_strict {x : ℝ} (h : x≠0) : strictSign (signOf x) x := by
  unfold signOf strictSign
  by_cases hx : 0<x
  · simp [hx]
  · simp [hx]
    exact lt_of_le_of_ne (le_of_not_gt hx) h

theorem patternSheets_dense (m : ℕ) : Dense (⋃ p : SignPattern m, patternSheet m p) := by
  rw [dense_iff_closure_eq]
  apply eq_univ_of_univ_subset
  rw [← (fullDegree_dense m).closure_eq]
  apply closure_minimal _ isClosed_closure
  intro w hw
  let n := (rawNormalizationHomeo m ⟨w,hw⟩).1
  let s := (rawNormalizationHomeo m ⟨w,hw⟩).2
  let d : ℕ → ℝ := fun j => if eRaw m n.val j=0 then 1 else 0
  let f : ℝ → RawWeights m := fun t => gaugeRaw m s.val (shiftNormalized m (fun j => t*d j) n).val
  have hfc : Continuous f := (continuous_gaugeRaw m).comp
    (continuous_const.prodMk (continuous_subtypeVal.comp (continuous_shift m d n)))
  have hf0 : f 0 = w := by
    unfold f
    have h : (fun j => 0*d j) = fun _ => (0:ℝ) := by funext j; simp
    rw [h,shift_zero]
    exact congrArg Subtype.val ((rawNormalizationHomeo m).symm_apply_apply ⟨w,hw⟩)
  have hpos : f '' Ioi (0:ℝ) ⊆ ⋃ p : SignPattern m, patternSheet m p := by
    rintro _ ⟨t,ht,rfl⟩
    let v := shiftNormalized m (fun j => t*d j) n
    have hne : ∀ j<m, eRaw m v.val j ≠ 0 := by
      intro j hj
      change eRaw m (shiftNormalized m _ n).val j ≠ 0
      rw [eRaw_shift hj]
      unfold d
      split
      · have htp : 0<t := ht
        linarith
      · simpa
    let p : SignPattern m := (signOf (rawMap m v.val (Fin.last (2^m))),
      (fun k => signOf (s.val k)),(fun j => signOf (eRaw m v.val j)))
    apply mem_iUnion.mpr
    refine ⟨p,v,s,rfl,?_,?_,?_⟩
    · exact signOf_strict v.property.1
    · intro k hk
      change strictSign (extendSign (fun i : Fin (2*m) => signOf (s.val i)) k) (s.val k)
      simp only [extendSign,dite_eq_left hk]
      exact signOf_strict (s.property.1 k)
    · intro j _ hj
      change strictSign (extendSign (fun i : Fin m => signOf (eRaw m v.val i)) j) (eRaw m v.val j)
      simp only [extendSign,dite_eq_left hj]
      exact signOf_strict (hne j hj)
  have h0 : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  have hh := image_closure_subset_closure_image hfc (mem_image_of_mem f h0)
  rw [hf0] at hh
  exact closure_mono hpos hh

end
end MF01.General
