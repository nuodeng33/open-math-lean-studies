module

public import PolygonXC.Curve

/-! Finite and adaptive errors on a compact continuum of tangent targets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set Filter
open scoped Topology

variable {n r j : ℕ} [NeZero n] {t : Fin n → ℝ}

def curveLimit (t : Fin n → ℝ) (r : ℕ) :=
  W_inf (strategy (n := n) (r := r)) (curve t)

theorem curve_adaptive (ht : StrictMono t) (hr : 1 ≤ r) : curveLimit t r = 0 := by
  let S := strategy (n := n) (r := r)
  obtain ⟨_,⟨u,_,rfl⟩,he,_⟩ :=
    exists_max_infDist_globalClosure S (compact_curve t) (curve_ne ht)
  let d : Dict n r := fun i _ => ⟨sweep t u i,sweep_bounds t u i⟩
  let p : Fin r := ⟨0,hr⟩
  let c : Coef r := fun b => if b = p then ⟨1,by constructor <;> norm_num⟩
    else ⟨0,by constructor <;> norm_num⟩
  have h : readout d c = sweep t u := by
    funext i
    unfold readout
    rw [Finset.sum_eq_single p]
    · simp [c,d]
    · intro b _ hb
      simp [c,hb]
    · simp
  have hm : sweep t u ∈ globalClosure S :=
    subset_closure (mem_iUnion.mpr ⟨d,⟨c,h⟩⟩)
  exact he.symm.trans (Metric.infDist_zero_of_mem hm)

theorem curve_convergence (ht : StrictMono t) (hr : 1 ≤ r) :
    Tendsto (curveErr t r) atTop (𝓝 0) := by
  let _ : Nonempty (Dict n r) := ⟨fun _ _ => ⟨0,by constructor <;> norm_num⟩⟩
  rw [← curve_adaptive ht hr]
  exact tendsto_W_atTop _ (compact_curve t) (curve_ne ht) strategy_ne

theorem finite_le_curve {m : ℕ} [NeZero m] (t : Fin n → ℝ)
    (A : Fin n → Fin m → ℝ) (hin : ∀ i, columns A i ∈ curve t) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j ≤ curveErr t r j := by
  let _ : Nonempty (Dict n r) := ⟨fun _ _ => ⟨0,by constructor <;> norm_num⟩⟩
  let S := strategy (n := n) (r := r)
  have hc := (finite_range (columns A)).isCompact
  have hn := range_nonempty (columns A)
  apply le_csInf (W_set_nonempty S (curve t) hj)
  rintro _ ⟨T,hT,hcT,rfl⟩
  apply (W_le_menuErr S hc hn T hT hcT).trans
  rw [menuErr_le_iff S hn T hT _ hc]
  rintro _ ⟨i,rfl⟩
  exact menuPointErr_le_menuErr S (compact_curve t) T hT (hin i)

theorem curve_positive (ht : StrictMono t) (hi : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (hr : j*(r+3)^2 < 4*n) : 0 < curveErr t r j :=
  (menu_pos t hi hj hr).trans_le (finite_le_curve t (tangent t) (has_sample ht) r hj)

theorem curve_necessary (ht : StrictMono t) (hi : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (h : curveErr t r j = 0) : 4*n ≤ j*(r+3)^2 :=
  le_of_not_gt fun e => (curve_positive ht hi hj e).ne' h

end PolygonXC.Dictionary
