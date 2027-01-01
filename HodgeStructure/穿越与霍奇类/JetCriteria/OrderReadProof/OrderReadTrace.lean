import OrderReadCore

noncomputable section
namespace OrderRead

open Module

variable {R W V T : Type*}
    [AddCommGroup R] [Module ℚ R] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup T] [Module ℚ T]
    {a b : R →ₗ[ℚ] W}
    {s : T →ₗ[ℚ] V} {lift : R →ₗ[ℚ] T} {p : V →ₗ[ℚ] W}

structure Witness (a b : R →ₗ[ℚ] W) (s : T →ₗ[ℚ] V)
    (lift : R →ₗ[ℚ] T) (p : V →ₗ[ℚ] W) where
  turn : T →ₗ[ℚ] T
  stable (t : T) : s t = 0 → s (turn t) = 0
  left (x : R) : p (s (lift x)) = a x
  right (x : R) : p (s (turn (lift x))) = b x

theorem trace_inj (r : Rows a b) (h : Witness a b s lift p) :
    Function.Injective (s.comp lift) := by
  intro x y e
  have e₀ : s (lift (x-y)) = 0 := by
    rw [map_sub,map_sub,show s (lift x) = s (lift y) from e,sub_self]
  have t := h.stable _ e₀
  apply sub_eq_zero.mp
  apply r.separate
  · rw [← h.left,e₀,map_zero,map_zero]
  · rw [← h.right,t,map_zero,map_zero]

theorem on_cover (h : Witness a b s lift p)
    (full : Function.Surjective (s.comp lift)) :
    p.range = a.range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨t,rfl⟩ := full v
    exact ⟨t,(h.left t).symm⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨s (lift t),h.left t⟩

theorem radical (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (noTop : ∀ x y, B (a x) (a y) = B (b x) (b y)) :
    ∀ u ∈ (fixed a b).range, ∀ v ∈ a.range, B u v = 0 := by
  intro u hu v hv
  obtain ⟨x,rfl,hx⟩ := (fixed_mem _).mp hu
  obtain ⟨y,rfl⟩ := hv
  rw [noTop,hx,map_zero,LinearMap.zero_apply]

end OrderRead
