module

public import MAISO2EqThree
public import MAISO2WidthSharp

@[expose] public section

/-! Closed scalar formula, in θ-loss, for the actual asymptotic
adaptive minimax value. The endpoint lower bound is an actual common
rational-query family and does not presume a real threshold can be asked. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

theorem radius_half {C : Family ScalarRows} (hs : small C) (ha : active C) :
    radius C = Metric.diam (C ())/2 := by
  have hn : (C ()).Nonempty := by obtain ⟨⟨⟩,h⟩ := ha; exact h
  rw [(ambient (small_compact hs) ha).2]
  simp [hn]

theorem dist_coord (u v : Theta) : dist u v = |coord v-coord u|/2 := by
  have he : dist u v = dist (u.val ()) (v.val ()) :=
    le_antisymm ((dist_pi_le_iff dist_nonneg).mpr (fun i => by cases i; exact le_rfl))
      (dist_le_pi_dist u.val v.val ())
  rw [he,Real.dist_eq,coord,coord,
    show 2*v.val ()-1-(2*u.val ()-1) = -(2*(u.val ()-v.val ())) by ring,abs_neg,
    abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  ring

theorem radius_upper (hb : 0 < B) (hd : 0 ≤ δ)
    {C : Family ScalarRows} (ha : active C) (hs : small C)
    (hC : C ≤ interval B) (hD : D guess C ≤ δ) : radius C ≤ width B δ/4 := by
  have hn : (C ()).Nonempty := by obtain ⟨⟨⟩,h⟩ := ha; exact h
  have hm (u v : Theta) (hu : u ∈ C ()) (hv : v ∈ C ()) (huv : coord u ≤ coord v) :
      dist u v ≤ width B δ/2 := by
    rw [dist_coord,abs_of_nonneg (sub_nonneg.mpr huv)]
    rcases eq_or_lt_of_le huv with he|hl
    · rw [he,sub_self]
      exact div_le_div_of_nonneg_right (width_sharp hb hd).1 (by norm_num)
    have hsub : two u v ≤ C := fun _ => insert_subset hu (singleton_subset_iff.mpr hv)
    obtain ⟨π,hπ⟩ := (compatible_iff guess C δ hs ha).mpr ⟨le_rfl,hD⟩
    have hD' := ((compatible_iff guess C δ (two_small u v) (two_active u v)).mp
      ⟨π,hsub.trans hπ⟩).2
    have hlow : -B ≤ coord u := (hC () hu).1
    have hhigh : coord v ≤ B := (hC () hv).2
    exact div_le_div_of_nonneg_right
      (bound_width hb hd hl hlow hhigh ((pair_iff huv hd).mp hD')) (by norm_num)
  obtain ⟨u,hu,v,hv,he⟩ := corners (small_compact hs ()) hn
  rw [radius_half hs ha,←he]
  rcases le_total (coord u) (coord v) with h|h
  · linarith [hm u v hu hv h]
  · linarith [hm v u hv hu h,dist_comm u v]

theorem floor_eq (hb : 0 < B) (hu : B ≤ 1) (hd : 0 ≤ δ) :
    F (interval B) guess δ = width B δ / 4 := by
  have hg := (guess_limit hb.le hd).1
  apply le_antisymm
  · obtain ⟨C,ha,hs,hC,hD,he⟩ := hg.1
    rw [←he]
    exact radius_upper hb hd ha hs hC hD
  · obtain ⟨hn,hh,hf⟩ := width_sharp hb hd
    let u := θ (B-width B δ) ⟨by linarith,by linarith⟩
    let v := θ B ⟨by linarith,hu⟩
    have he : coord u = B-width B δ := coord_θ _
    have he' : coord v = B := coord_θ _
    have hc : two u v ≤ interval B := by
      intro i x hx
      change coord x ∈ Icc _ _
      rcases (show x = u ∨ x = v by simpa [two] using hx) with rfl|rfl
      · rw [he]; constructor <;> linarith
      · rw [he']; constructor <;> linarith
    have hD : D guess (two u v) ≤ δ := by
      rw [pair_iff (by linarith : coord u ≤ coord v) hd,he,he']
      exact hf
    apply le_trans _ (hg.2 ⟨two u v,two_active _ _,two_small _ _,hc,hD,rfl⟩)
    rw [radius_half (two_small u v) (two_active u v),two,Metric.diam_pair,dist_coord,he,he',
      sub_sub_cancel,abs_of_nonneg hn]
    linarith

theorem phase_limit (hb : 0 < B) (hu : B < 1) (hd : 0 ≤ δ)
    {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    (∀ n, width B δ/4 ≤ R (experiment (interval B) guess δ) ζ n) ∧
    Tendsto (R (experiment (interval B) guess δ) ζ) atTop (𝓝 (width B δ/4)) := by
  rw [←floor_eq hb hu.le hd]
  exact (guess_limit hb.le hd).2 ζ hz

#print axioms floor_eq
#print axioms phase_limit

end
end MAIS.O2.Scalar
