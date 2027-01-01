import IncidenceFlagForm

namespace IncidenceFlag
variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem scalar_shift_unit {N : Module.End K V} (hn : IsNilpotent N)
    (c : K) (hc : c ≠ 0) : IsUnit (algebraMap K (Module.End K V) c + N) :=
  hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hc).map _) (Algebra.commutes c N).symm

theorem zero_word (A : ι → Module.End K V) (i : ι) (ha : IsUnit (A i))
    (x : List ι → V) (hx : Form 0 x) (hz : ∀ l, wedgeD A x l = 0) : ∀ l, x l = 0 := by
  intro l
  cases l with
  | cons j t => exact hx.1 _ (by simp)
  | nil =>
    have hm : A i (x []) = 0 := by simpa [wedgeD] using hz [i]
    obtain ⟨u, hu⟩ := ha
    rw [← hu] at hm
    have h := congrArg (⇑(↑u⁻¹ : Module.End K V)) hm
    simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self, map_zero] using h

theorem contract_word (A : ι → Module.End K V) (h : ∀ i j, Commute (A i) (A j))
    (i : ι) (ha : IsUnit (A i)) {n : ℕ} (x : List ι → V) (hx : Form (n+1) x)
    (hz : ∀ l, wedgeD A x l = 0) : ∃ y, Form n y ∧ wedgeD A y = x := by
  obtain ⟨u, hu⟩ := ha
  let g : Module.End K V := ↑u⁻¹
  have hg : ∀ j v, g (A j v) = A j (g v) := fun j v =>
    DFunLike.congr_fun (Commute.units_inv_left (u := u) (hu.symm ▸ h i j : Commute
       (↑u : Module.End K V) (A j))).eq v
  refine ⟨fun l => g (x (i :: l)), map_form (insert_form hx i) g, ?_⟩
  funext l
  have he : A i (x l) = wedgeD A (fun t => x (i :: t)) l := sub_eq_zero.mp (hz (i :: l))
  rw [← natural A A g hg (fun t => x (i :: t)), ← he, ← hu]
  change (↑u⁻¹ : Module.End K V) ((↑u : Module.End K V) (x l)) = x l
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

end IncidenceFlag
