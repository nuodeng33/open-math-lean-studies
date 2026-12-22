module

public import StructureCompetition.TranslatedMatrices.Decay

/-! A small-rank translated lower bound forces ordinary positive semidefiniteness. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A B : Mat n} {κ : ℝ} {d : ℕ} {x : ℝ → Vec n}

lemma pair_sub_left (A : Mat n) (u v w : Vec n) :
    pair A (u-v) w = pair A u w - pair A v w := sub_dotProduct _ _ _

lemma pair_add_left (A : Mat n) (u v w : Vec n) :
    pair A (u+v) w = pair A u w + pair A v w := add_dotProduct _ _ _

lemma pair_add_right (A : Mat n) (u v w : Vec n) :
    pair A u (v+w) = pair A u v + pair A u w := by
  rw [pair,mulVec_add,dotProduct_add]
  rfl

lemma quad_replace (h : A.IsSymm) {u v : Vec n} (he : Perp (support A) (u-v)) :
    quad A u = quad A v := by
  have hh (w) : pair A u w = pair A v w := by
    rw [← sub_eq_zero,← pair_sub_left]
    exact pair_left_zero he _
  exact (hh u).trans ((pair_symm h v u).trans (hh v))

theorem positive (h : A.IsSymm) (hl : Lower A κ) (hk : 2*((A.rank-1 : ℕ):ℝ) < κ) :
    A.PosSemidef := by
  rw [psd_iff h]
  intro u
  obtain ⟨x,hx,he⟩ := lift_match (support A) u
  rw [support_rank] at hx
  obtain ⟨r,hr,ht⟩ := hl.test hk hx
  refine le_of_tendsto hr ?_
  filter_upwards [ht,he] with t ht' he'
  exact ht'.trans_eq (quad_replace h he')

theorem test_zero (ha : Lower A κ) (hb : Lower B κ) (hk : 2*(d:ℝ) < κ)
    (hx : Lift d x) (hp : ∀ᶠ t in atTop, Perp (support (A+B)) (x t)) :
    Tendsto (fun t => quad A (x t)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hx'⟩ := ha.test hk hx
  obtain ⟨s,hs,hy'⟩ := hb.test hk hx
  have hs' : Tendsto (fun t => -s t) atTop (𝓝 0) := by simpa only [neg_zero] using hs.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hs' hx' ?_
  filter_upwards [hp,hy'] with t ht hy
  have h0 : quad (A+B) (x t) = 0 := pair_left_zero ht _
  rw [quad_add] at h0
  linarith

end

end StructureCompetition.TranslatedMatrices
