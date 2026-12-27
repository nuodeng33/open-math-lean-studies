import FirstPoleChoice

/-! Five disjoint choices when the high coefficients escape. The fifth
and sixth remainder cases include ties with the eighth coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Six
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {Y T : Six K} {U V : K}

inductive Low (D : Six K) (F G : K) : Prop
  | fifth (pivot : D.g = 1) (lead : v (G-3)<1) (unit : v G=1) : Low D F G
  | sixth (small : v D.g<1) (lost : v G<1) (pivot : D.f=1)
      (lead : v (F-3)<1) (unit : v F=1) : Low D F G
  | octic (small : v D.g<1) (lost : v G<1) (lower : v D.f<1)
      (gone : v F<1) (pivot : D.d=1) : Low D F G

inductive Leading (D : Six K) (F G : K) : Prop
  | tenth (pivot : D.a = 1) : Leading D F G
  | ninth (small : v D.a<1) (pivot : D.b = 1) : Leading D F G
  | tail (ha : v D.a<1) (hb : v D.b<1) (hz : v D.z<1)
      (hf : v (F-3*D.f)<1) (hg : v (G-3*D.g)<1)
      (cases : Low v D F G) : Leading D F G

variable (h₂ : v 2 ≤ 1) (h₃ : v 3 = 1)
include h₃ in
lemma low_unit {x y : K} (h : v (y-3*x)<1) (hx : x=1) :
    v (y-3)<1 ∧ v y=1 := by
  rw [hx,mul_one] at h
  refine ⟨h,?_⟩
  have hu : v (3+(y-3))=v 3 := v.map_add_eq_of_lt_left (h.trans_eq h₃.symm)
  rw [add_sub_cancel,h₃] at hu
  exact hu

include h₃ in
lemma low_small {x y : K} (h : v (y-3*x)<1) (hx : v x<1) : v y<1 := by
  have hu := v.map_add_lt h (times_small v h₃.le hx)
  rwa [sub_add_cancel] at hu

include h₂ h₃ in
theorem priority (h : equations Y T U V) (hy : tiny v Y)
    (hd : bounded v T) (k : Fin 6) (hk : slots T k = 1)
    (hs : ∀ i, i<k → v (slots T i)<1) : Leading v T U V := by
  by_cases first : k=0
  · subst k
    exact .tenth hk
  have a : v T.a < 1 := hs 0 (by omega)
  by_cases second : k=1
  · subst k
    exact .ninth a hk
  have b : v T.b < 1 := hs 1 (by omega)
  obtain ⟨hz,hf,hg⟩ := leading_remainders v h hy h₂ h₃ a b hd.2.2.1
  refine .tail a b hz hf hg ?_
  by_cases fifth : k=2
  · subst k
    have z := low_unit v h₃ hg hk
    exact .fifth hk z.1 z.2
  have g : v T.g<1 := hs 2 (by omega)
  have vg := low_small v h₃ hg g
  by_cases sixth : k=3
  · subst k
    have z := low_unit v h₃ hf hk
    exact .sixth g vg hk z.1 z.2
  have f : v T.f<1 := hs 3 (by omega)
  have vf := low_small v h₃ hf f
  by_cases octic : k=4
  · subst k
    exact .octic g vg f vf hk
  have he : k=5 := by omega
  subst k
  change T.z=1 at hk
  rw [hk,map_one] at hz
  exact False.elim (lt_irrefl _ hz)

include h₂ h₃ in
theorem weighted_alternatives [IsAlgClosed K] (h : equations Y T U V) (hy : bounded v Y) :
    bounded v T ∨ ∃ r : K, r≠0 ∧ v r<1 ∧ bounded v (T.atScale r) ∧
      Leading v (T.atScale r) (r^6*U) (r^7*V) := by
  by_cases hd : bounded v T
  · exact Or.inl hd
  obtain ⟨r,k,hr,hv,hb,hk,hs⟩ := choose_scale v T hd
  exact Or.inr ⟨r,hr,hv,hb,priority v h₂ h₃ (h.scale r) (scaled_target v hy hv) hb k hk hs⟩

#print axioms low_unit
#print axioms low_small
#print axioms priority
#print axioms weighted_alternatives
end
end MultiplicationBudget.BReflection.GeometricMass.Six
