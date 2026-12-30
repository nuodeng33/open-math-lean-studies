import KSFinalAjBasis

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

/-- All quadratic changes produced by first-order adjustments of a lift. -/
def shadow (U : Submodule K V) := Submodule.span K {q : Quad K V |
  ∃ x∈U, ∃ y : V, q=times K x y}

theorem shadow_in (U : Submodule K V) {x : V} (hx : x∈U) (y : V) :
    times K x y∈shadow U :=
  Submodule.subset_span ⟨x,hx,y,rfl⟩

theorem shadow_bot : shadow (⊥ : Submodule K V)=⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  exact times_zero.mpr (.inl hx)

theorem vanishes {U : Submodule K V} {b : forms K V} :
    b∈(shadow U).dualCoannihilator ↔ ∀ x∈U, ∀ y, b.val x y=0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · exact fun h x hx y => h _ (shadow_in U hx y)
  intro h p hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨x,hx,y,rfl⟩ := hq
    exact h x hx y
  | zero => rfl
  | add _ _ _ _ ih ij => simp [ih,ij]
  | smul _ _ _ ih => simp [ih]

def restrictAlong (f : V→ₗ[K] B) : forms K B →ₗ[K] forms K V where
  toFun b := ⟨((f.dualMap).comp b.val).comp f,fun x y => b.property _ _⟩
  map_add' _ _ := by apply Subtype.ext;ext;rfl
  map_smul' _ _ := by apply Subtype.ext;ext;rfl

theorem restrict_apply (f : V→ₗ[K] B) (b : forms K B) (x y : V) :
    (restrictAlong f b).val x y=b.val (f x) (f y) := rfl

theorem restrict_inj {f : V→ₗ[K] B} (h : Function.Surjective f) :
    Function.Injective (restrictAlong f) := by
  intro b c he
  apply Subtype.ext
  ext x y
  obtain ⟨x,rfl⟩ := h x
  obtain ⟨y,rfl⟩ := h y
  exact congrArg (fun p : forms K V => p.val x y) he

end ArtinJets
end
end KSFinal
