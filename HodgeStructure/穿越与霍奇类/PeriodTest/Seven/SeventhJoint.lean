import SeventhCover

/-! One common neighbor suffices in the large-degree Koszul graph. -/
namespace Seventh
open Finset
variable {ι κ ρ C : Type*} [Fintype ι] [LinearOrder ι]
variable {x u v : ι → ℕ} {b : ι → Fin 4}

omit [LinearOrder ι] in
theorem wtAdd (x y : ι → ℕ) : wt (fun i ↦ x i + y i) = wt x + wt y :=
  Finset.sum_add_distrib

omit [LinearOrder ι] in
theorem residual (hm : ∀ i, u i ≤ x i) :
    wt (fun i ↦ x i - u i) + wt u = wt x := by
  rw [← wtAdd]
  congr 1
  funext i
  exact Nat.sub_add_cancel (hm i)

theorem common (N : Fintype.card ι = 43) (hx : 109 ≤ wt x)
    (hu : table b u) (hv : table b v)
    (hux : ∀ i, u i ≤ x i) (hvx : ∀ i, v i ≤ x i) :
    ∃ w, table b w ∧ (∀ i, u i + w i ≤ x i) ∧ (∀ i, v i + w i ≤ x i) := by
  let m := fun i ↦ max (u i) (v i)
  have hmax (i : ι) : m i ≤ x i := max_le (hux i) (hvx i)
  have hb : wt m ≤ wt (fun i ↦ u i + v i) :=
    sum_le_sum (fun i _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  rw [wtAdd,packetWt hu,packetWt hv] at hb
  have hres := residual hmax
  obtain ⟨w,hw,hle⟩ := cover N b (show 95 ≤ wt (fun i ↦ x i - m i) by omega)
  have h (i : ι) : w i ≤ x i - max (u i) (v i) := hle i
  refine ⟨w,hw,fun i ↦ ?_,fun i ↦ ?_⟩ <;>
    specialize h i <;> specialize hux i <;> specialize hvx i <;> omega

def exchange (b : ι → Fin 4) (t : ℕ) (f : (ι → ℕ) → (ι → ℕ) → C) : Prop :=
  ∀ u v w, table b u → table b v → wt w + 14 = t →
    f u (fun i ↦ v i + w i) = f v (fun i ↦ u i + w i)

theorem edge {f : (ι → ℕ) → (ι → ℕ) → C} {t : ℕ} (hx : wt x = t)
    (he : exchange b t f) (hu : table b u) (hv : table b v)
    (h : ∀ i, u i + v i ≤ x i) :
    f u (fun i ↦ x i - u i) = f v (fun i ↦ x i - v i) := by
  let w := fun i ↦ x i - (u i + v i)
  have hw : wt w + 14 = t := by
    have h1 := residual h
    rw [wtAdd,packetWt hu,packetWt hv] at h1
    exact h1.trans hx
  have l : (fun i ↦ x i - u i) = (fun i ↦ v i + w i) := by
    funext i
    have h' := h i
    unfold w
    omega
  have r : (fun i ↦ x i - v i) = (fun i ↦ u i + w i) := by
    funext i
    have h' := h i
    unfold w
    omega
  rw [l,r]
  exact he u v w hu hv hw

theorem allEqual {f : (ι → ℕ) → (ι → ℕ) → C} {t : ℕ} (N : Fintype.card ι = 43)
    (ht : 109 ≤ t) (hx : wt x = t) (he : exchange b t f)
    (hu : table b u) (hv : table b v) (hux : ∀ i, u i ≤ x i) (hvx : ∀ i, v i ≤ x i) :
    f u (fun i ↦ x i - u i) = f v (fun i ↦ x i - v i) := by
  obtain ⟨w,hw,uw,vw⟩ := common N (by omega : 109 ≤ wt x) hu hv hux hvx
  exact (edge hx he hu hw uw).trans (edge hx he hv hw vw).symm

end Seventh
