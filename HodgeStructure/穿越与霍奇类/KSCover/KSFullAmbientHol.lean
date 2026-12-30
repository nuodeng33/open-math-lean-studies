import KSFullAmbientDetect

namespace KSAmbient
open KSGerm Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev U := V × V
abbrev AmbientGerm := Germ (𝓝 (0:U)) ℂ

def regular (f : U → ℂ) :=
  ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x ∧ DifferentiableAt ℂ f x

def functions : Subring AmbientGerm where
  carrier := {g | ∃ f : U → ℂ, regular f ∧ (f:AmbientGerm) = g}
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ =>
     ⟨contDiffAt_const,differentiableAt_const _⟩,rfl⟩
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ =>
     ⟨contDiffAt_const,differentiableAt_const _⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,u,rfl⟩ ⟨g,v,rfl⟩
    refine ⟨f+g,?_,rfl⟩
    filter_upwards [u,v] with x h k
    exact ⟨h.1.add k.1,h.2.add k.2⟩
  mul_mem' := by
    rintro _ _ ⟨f,u,rfl⟩ ⟨g,v,rfl⟩
    refine ⟨f*g,?_,rfl⟩
    filter_upwards [u,v] with x h k
    exact ⟨h.1.mul k.1,h.2.mul k.2⟩
  neg_mem' := by
    rintro _ ⟨f,u,rfl⟩
    refine ⟨-f,?_,rfl⟩
    filter_upwards [u] with x h
    exact ⟨h.1.neg,h.2.neg⟩

abbrev S := ↥functions

def term {f : U → ℂ} (h : regular f) : S := ⟨(f:AmbientGerm),f,h,rfl⟩

theorem presentsLarge (a : S) : ∃ f : U → ℂ, ∃ h : regular f, term h = a := by
  obtain ⟨f,h,e⟩ := a.property
  exact ⟨f,h,Subtype.ext e⟩

theorem forward (A : U →L[ℂ] V) : Tendsto A (𝓝 0) (𝓝 0) := by
  simpa using (A.continuous.continuousAt (x:=0)).tendsto

theorem backward (A : V →L[ℂ] U) : Tendsto A (𝓝 0) (𝓝 0) := by
  simpa using (A.continuous.continuousAt (x:=0)).tendsto

theorem large {f : V → ℂ} (h : good f) (A : U →L[ℂ] V) : regular (f ∘ A) := by
  filter_upwards [(forward A).eventually h] with x e
  exact ⟨e.1.comp x (A.restrictScalars ℝ).contDiff.contDiffAt,
    e.2.comp x A.differentiable.differentiableAt⟩

theorem small {f : U → ℂ} (h : regular f) (A : V →L[ℂ] U) : good (f ∘ A) := by
  filter_upwards [(backward A).eventually h] with x e
  exact ⟨e.1.comp x (A.restrictScalars ℝ).contDiff.contDiffAt,
    e.2.comp x A.differentiable.differentiableAt⟩

end
end KSAmbient