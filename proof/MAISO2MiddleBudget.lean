module

public import MAISO2CountRisk
public import MAISO2MiddleLower

@[expose] public section

/-! Exact finite attainment at and above the first transition up
to the zero-query transition. The budget is uniform in the flip rate. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {r u ζ : ℝ}

theorem middle_params (hb : 0 < B) (hu : B < 1) (hδ : cut B ≤ δ) (hd : δ < B/2) :
    ∃ u r : ℝ, 0 < u ∧ u ≤ 1/3 ∧ 0 < r ∧ r ≤ 1 ∧ B = r*(1+u) ∧
      2*δ = r*(1-u^2) ∧ width B δ = 2*r := by
  let u := 1-2*δ/B
  let r := B^2/(2*(B-δ))
  have hv : 0 < B-δ := by linarith
  have hu' : 0 < u := sub_pos.mpr ((div_lt_one hb).mpr (by linarith))
  have hr : 0 < r := by unfold r; positivity
  have hB : B = r*(1+u) := by unfold r u;field_simp;ring
  refine ⟨u,r,hu',?_,hr,?_,hB,?_,?_⟩
  · have hs : B ≤ δ*(B+2) := (div_le_iff₀ (by positivity : 0 < B+2)).mp hδ
    have hd' := (cut_pos hb).trans_le hδ
    unfold u
    field_simp; nlinarith
  · nlinarith
  · unfold r u;field_simp;ring
  · have hw : width B δ = highWidth B δ := by
      unfold width
      split
      · rename_i hk
        rw [le_antisymm hk hδ]
        exact width_cut hb
      · rfl
    rw [hw]
    unfold highWidth r;field_simp

theorem mid_mean (hr : 0 < r) (hB : B = r*(1+u))
    (hδ : 2*δ = r*(1-u^2)) {v : Batch} {F : ℝ → ℝ}
    (he : middle_output u v F) (hv : v.b = 1-2*ζ)
    {π : Policy Trial} {y : Theta} (hy : (π,y) ∈ experiment (interval B) guess δ ()) :
    |coord y - avgCount (freqAt ζ π identityQuery) v.size (fun k => r*samples v F k)| ≤ r := by
  let z := 2 * freqAt 0 π identityQuery - 1
  have hz : |z| ≤ 1 := by
    have h := freq_unit (by norm_num : (0:ℝ) ∈ Ico (0:ℝ) (1/2)) π identityQuery
    rw [abs_le];unfold z;constructor <;>linarith [h.1,h.2]
  have hq : freqAt ζ π identityQuery = coinAt v.b z := by
    unfold z coinAt freqAt;rw [hv];ring
  obtain ⟨hl,hh⟩ := identity_legal hy.2
  have h1 : |coord y/r| ≤ 1+u := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm,←hB]
    exact abs_le.mpr hy.1
  have h2 : -(1+z)*(coord y/r) ≤ 1-u^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hr,mul_comm (1-u^2),←hδ]
    unfold z;linarith only [hl]
  have h3 : (1-z)*(coord y/r) ≤ 1-u^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hr,mul_comm (1-u^2),←hδ]
    unfold z;linarith only [hh]
  rw [hq,avg_mul,show coord y - r*avgCount (coinAt v.b z) v.size (samples v F) =
    r*(coord y/r-runMean v F z) by rw [runMean,mul_sub,mul_div_cancel₀ _ hr.ne'],
    abs_mul,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (he.2 z hz _ h1 h2 h3)

#print axioms middle_params
#print axioms mid_mean

theorem middle_attained (hb : 0 < B) (hu : B < 1) (hδ : cut B ≤ δ) (hd : δ < B/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ ∈ Ico (0:ℝ) (1/2), ∃ n : ℕ,
      (n:ℝ)*(1-2*ζ)^2 ≤ C ∧
      R (experiment (interval B) guess δ) ζ n = F (interval B) guess δ := by
  have hp := (cut_pos hb).trans_le hδ
  obtain ⟨u,r,h1,h2,hr,hr',hB,hD,hw⟩ := middle_params hb hu hδ hd
  obtain ⟨C,hC,hc⟩ := cap_of_bulk (arc_estimator h1 h2)
  refine ⟨C,hC,?_⟩
  intro ζ hz
  obtain ⟨v,hv,hv',F,hF⟩ := hc _ (show 1-2*ζ ∈ Ioc (0:ℝ) 1 from
    ⟨by linarith [hz.2],by linarith [hz.1]⟩)
  let f := fun k => r*samples v F k
  have hfr (k : ℕ) : |f k| ≤ r/2 := by
    unfold f samples;rw [abs_mul,abs_of_pos hr]
    linarith only [mul_le_mul_of_nonneg_left (hF.1 (v.loc k)) hr.le]
  have hf (k : ℕ) : |f k| ≤ 1 := by linarith [hfr k]
  refine ⟨v.size,by simpa only [Batch.eff,hv] using hv',?_⟩
  rw [floor_eq hb hu.le hp.le]
  refine le_antisymm ?_ ((phase_limit hb hu hp.le hz).1 _)
  refine csInf_le (ceil_bdd (possible (interval_active hb.le) guess hp.le) hz _)
    ⟨_,repeated identityQuery ζ (countReport f hf) v.size,?_⟩
  rintro π ⟨⟩ y hy
  rw [hw,show 2*r/4 = r/2 by ring]
  exact count_loss (a:=0) hf (fun k => by rw [sub_zero];exact hfr k)
    (freq_unit hz π identityQuery) (mid_mean hr hB hD hF hv hy)

theorem phase_middle (hb : 0 < B) (hu : B < 1) (hδ : cut B ≤ δ) (hd : δ < B/2) :
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc (0:ℝ) g, ∀ ζ ∈ Ico (0:ℝ) (1/2),
      ∃ n : ℕ, IsLeast {m : ℕ | R (experiment (interval B) guess δ) ζ m ≤
        F (interval B) guess δ+γ} n ∧
        c/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C/(1-2*ζ)^2 := by
  obtain ⟨C,hC,h1⟩ := middle_attained hb hu hδ hd
  obtain ⟨g,c,hg,hc,h2⟩ := near_floor_lower hb hu ((cut_pos hb).trans_le hδ).le hd
  refine ⟨g,c,C,hg,hc,hC,?_⟩
  intro γ hγ ζ hz
  obtain ⟨m,hm,hF⟩ := h1 ζ hz
  have h3 : R (experiment (interval B) guess δ) ζ m ≤ F (interval B) guess δ+γ :=
    hF.le.trans (le_add_of_nonneg_right hγ.1)
  have he : ∃ n : ℕ, R (experiment (interval B) guess δ) ζ n ≤ F (interval B) guess δ+γ := ⟨m,h3⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩,
    h2 γ hγ.2 ζ hz _ (Nat.find_spec he), (Nat.cast_le.mpr (Nat.find_min' he h3)).trans
      ((le_div_iff₀ (sq_pos_of_pos (by linarith [hz.2] : 0 < 1-2*ζ))).mpr hm)⟩

#print axioms middle_attained
#print axioms phase_middle

end
end MAIS.O2.Scalar
