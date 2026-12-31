import TorelliPowers
noncomputable section
namespace Torelli
open LinearMap Module

variable {E H D C : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

variable (s : Frame E H D C)

def sensed : LinearMap.ker s.j →ₗ[ℚ] H := (readout s).comp s.j.ker.subtype

def relativeShift : LinearMap.ker s.abs →ₗ[ℚ] E := (stepMap s).comp s.abs.ker.subtype

theorem projects (z : LinearMap.ker s.j) : s.res (sensed s z) = 0 :=
  (section_res s z).trans z.property

theorem zero_label (x : E) (h : s.abs x = 0) : s.j (s.mark x) = 0 := by
  rw [← s.commute,h,map_zero]

theorem cancel_abs (z : LinearMap.ker s.j) :
    ∃ x, s.abs x = 0 ∧ s.mark x = -z.val := by
  obtain ⟨x,hx,hz⟩ := s.primitive _ (projects s z)
  exact ⟨x - s.sectionMap z, by rw [map_sub,hz]; exact sub_self _,
    by rw [map_sub,hx,s.right,zero_sub]⟩

theorem restricted_move (x : E) (h : s.abs x = 0) :
    stepMap s x = s.tau (readout s (-s.mark x)) := by
  rw [change,h,zero_sub,map_neg (readout s)]

theorem range_identity : LinearMap.range (relativeShift s) =
    LinearMap.range (s.tau.comp (sensed s)) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨⟨-s.mark x,?_⟩,(restricted_move s x x.property).symm⟩
    exact LinearMap.mem_ker.mpr (by rw [map_neg,zero_label s x x.property,neg_zero])
  · rintro ⟨z,rfl⟩
    obtain ⟨x,hx,hz⟩ := cancel_abs s z
    refine ⟨⟨x,hx⟩,?_⟩
    change stepMap s x = s.tau (readout s z)
    rw [restricted_move s x hx,hz,neg_neg]

theorem visible_images : LinearMap.range (relativeShift s) =
    (LinearMap.range (sensed s)).map s.tau := by
  rw [range_identity,LinearMap.range_comp]

theorem fixes_iff :
    (∀ x : E, s.abs x = 0 → s.g x = x) ↔
    ∀ z : LinearMap.ker s.j, s.tau (sensed s z) = 0 := by
  constructor
  · intro h z
    obtain ⟨x,hx,hz⟩ := cancel_abs s z
    have he : stepMap s x = 0 := sub_eq_zero.mpr (h x hx)
    rw [restricted_move s x hx,hz,neg_neg] at he
    exact he
  · intro h x hx
    apply sub_eq_zero.mp
    change stepMap s x = 0
    rw [restricted_move s x hx]
    exact h ⟨-s.mark x,by rw [LinearMap.mem_ker,map_neg,zero_label s x hx,neg_zero]⟩

end Torelli
