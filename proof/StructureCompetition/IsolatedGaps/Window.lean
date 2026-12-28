module

public import StructureCompetition.IsolatedGaps.Families

/-! Simultaneous misses occur exactly in the open half-unit window for the two basic families. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l : Level} {Y : ℝ[X]} {z g c : ℝ}

theorem miss_bounds (hy : Head l Y z 1 g) (hm : Miss l c Y) :
    2 < z ∧ z < 4 ∧ g^2 + 4 * displacement l c ^ 2 < 1 := by
  obtain ⟨hp,hn⟩ := (miss_iff hy c).mp hm
  have h₁ := (radius_ge ..).trans_lt hp
  have h₂ := (radius_ge ..).trans_lt hn
  unfold residual at h₁ h₂
  simp only [hy.reduced_fifth,Side.sign] at h₁ h₂
  exact ⟨by linarith [radius_nonneg l .minus c (residual l .minus Y z g)],
    by linarith [radius_nonneg l .plus c (residual l .plus Y z g)],by linarith⟩

lemma window (x : ℝ) : 4*x^2 < 1 ↔ |x| < 1/2 := by
  constructor
  · intro h
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (x+1/2),sq_nonneg (x-1/2)]
  intro h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  nlinarith

lemma Miss.window_lt (hm : Miss l c Y) (hy : Head l Y z 1 g) : |displacement l c| < 1/2 :=
  (window _).mp (by linarith [(miss_bounds hy hm).2.2,sq_nonneg g])

lemma residual_header (l : Level) (σ : Side) (z : ℝ) :
    residual l σ (header l z 1) z 0 = 0 := by
  rw [residual,reduced,tail,sub_self]
  exact (strip_rule _ _).fix (by intro i _; simp)

theorem center_miss (l : Level) (c : ℝ) :
    Miss l c (header l 3 1) ↔ |displacement l c| < 1/2 := by
  rw [miss_iff (header_rows l 3 1),residual_header,residual_header,radius_zero,radius_zero,← window]
  norm_num

theorem joint_gap (l : Level) (c : ℝ) :
    (∃ Y z g, Head l Y z 1 g ∧ Miss l c Y) ↔ |displacement l c| < 1/2 := by
  constructor
  · rintro ⟨Y,z,g,hy,hm⟩
    exact hm.window_lt hy
  exact fun h => ⟨_,3,0,header_rows l 3 1,(center_miss _ _).mpr h⟩

theorem full_coverage (hc : 1/2 ≤ |displacement l c|) (hy : Head l Y z 1 g) :
    Hit l .plus c Y ∨ Hit l .minus c Y := by
  by_contra! h
  exact hc.not_gt (Miss.window_lt h hy)

theorem single_miss (l : Level) (σ : Side) (c : ℝ) :
    ∃ Y z g, Head l Y z 1 g ∧ ¬Hit l σ c Y := by
  let x := 2*σ.sign*displacement l c
  have hb := unitRow_bare l x
  have hy := head_add l 3 1 hb.1
  refine ⟨_,3,_,hy,?_⟩
  rw [hit_iff hy,residual,bare_reduced _ hb,radius]
  change ¬threshold σ 3 ≤ normSq l (unitRow l x - unitRow l x)
  rw [sub_self,normSq_zero,threshold]
  norm_num

theorem isolate (j l : Level) :
    (∃ Y z g, Head l Y z 1 g ∧ Miss l (j.budget:ℝ) Y) ↔ l = j := by
  rw [joint_gap,displacement,abs_lt]
  cases l <;> cases j <;> norm_num [Level.budget,Level.k]

end

end StructureCompetition.IsolatedGaps
