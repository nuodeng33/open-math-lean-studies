module

public import StructureCompetition.Transition45.Persistent

/-! Fix a real table parameter while retaining all remaining ordinary directions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : B} {q r : ℝ} {x : Shape} {W S : (ℝ × B) × Shape → Shape}
    {V : Set ((ℝ × B) × Shape)} {σ : Signs}
open Metric

def place (q : ℝ) (z : B × Shape) := ((q,z.1),z.2)
def restrictTable (S : (ℝ × B) × Shape → Shape) (q : ℝ) := S ∘ place q

def hall (S : (ℝ × B) × Shape → Shape) (p : B) (r q : ℝ) (σ : Signs) :=
  place q ⁻¹' jointRegion S (0,p) r σ

theorem place_analytic (q : ℝ) (z : B × Shape) :
    AnalyticAt ℝ (place q) z :=
  (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd

omit [NormedSpace ℝ B] in
theorem hall_image (hq : q ∈ ball (0:ℝ) r) :
    hall S p r q σ = jointRegion (restrictTable S q) p r σ := by
  ext z
  constructor
  · rintro ⟨⟨⟨t,b⟩,w⟩,⟨ht,hw⟩,eq⟩
    change ((t,b),S ((t,b),w)) = ((q,z.1),z.2) at eq
    have st : t=q := congrArg (fun z => z.1.1) eq
    subst t
    have hb : b ∈ ball p r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at ht
      exact ht.2
    have h₁ : b = z.1 := congrArg (fun z => z.1.2) eq
    have h₂ : S ((q,b),w) = z.2 := congrArg Prod.snd eq
    exact ⟨(b,w),⟨hb,hw⟩,Prod.ext h₁ h₂⟩
  rintro ⟨⟨b,u⟩,⟨hb,hu⟩,rfl⟩
  exact ⟨((q,b),u),⟨by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hq,hb⟩,hu⟩,rfl⟩

omit [NormedSpace ℝ B] in
theorem hall_contains {a : Shape} (hq : q ∈ ball (0:ℝ) r)
    (ha : a ∈ region S (q,p) r σ) : (p,a) ∈ hall S p r q σ := by
  have pos : 0 < r := dist_nonneg.trans_lt hq
  have hx : (q,p) ∈ ball (0,p) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hq,pos⟩
  exact slice_subset hx ha

end
end StructureCompetition.Transition45
