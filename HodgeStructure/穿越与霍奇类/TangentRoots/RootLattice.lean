import RootIncidence

namespace TangentRoots

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

variable {b : Form V ℤ} {s : Form V A}

theorem saturation [Module.Finite ℤ V] (ha : ClearOdd A) (hb : Symmetric b)
    (hs : Symmetric s) (hr : Roots b s) {e : V} (he : Active b e) (h₀ : s e = 0) :
    ∀ x y, s x y = 0 := by
  let I := Ideal.span ({2} : Set ℤ)
  have hi : (2 : ℤ) ∈ I := Ideal.mem_span_singleton.mpr (dvd_refl _)
  have hfg : s.range.FG := by
    rw [← Submodule.map_top]
    exact Submodule.FG.map s Module.Finite.fg_top
  have hin : s.range ≤ I • s.range := by
    intro z hz
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨y,hy⟩ := even_image ha hb hs hr he h₀ x
    rw [hy]
    exact Submodule.smul_mem_smul hi ⟨y,rfl⟩
  obtain ⟨k,hk,hzero⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ hfg hin
  have hk2 : 2 ∣ (k - 1) := Ideal.mem_span_singleton.mp hk
  intro x y
  have hxy := hzero (s x) ⟨x,rfl⟩
  exact ha k (s x y) (by omega) (by
    rw [← LinearMap.smul_apply,hxy,LinearMap.zero_apply])

def eliminate (b : Form V ℤ) (s : Form V A) (e f : V) : Form V A :=
  (b e f) • s - b.compr₂ (LinearMap.smulRight LinearMap.id (s e f))

theorem eliminate_apply (e f x y : V) :
    eliminate b s e f x y = b e f • s x y - b x y • s e f := rfl

theorem paired_anchor (hr : Roots b s) (hne : ∃ x, Active b x) :
    ∃ e f, b e f % 2 = 1 ∧ ZeroOnPlane b s e := by
  obtain ⟨x,w,hw⟩ := hne
  obtain ⟨v,hv⟩ := hr x ⟨w,hw⟩
  exact ⟨x + (2 : ℤ) • v,w,by rw [change_reading,hw],hv⟩

/-- Orthogonal products determine the obstruction map up to trace. -/
theorem factor [Module.Finite ℤ V] (ha : ClearOdd A)
    (hb : Symmetric b) (hs : Symmetric s) (hr : Roots b s)
    (hne : ∃ x, Active b x) :
    ∃ e f, b e f % 2 = 1 ∧ ∀ x y, b e f • s x y = b x y • s e f := by
  obtain ⟨e,f,hf,he⟩ := paired_anchor hr hne
  have h₁ : Symmetric (eliminate b s e f) := by
    intro x y
    rw [eliminate_apply,eliminate_apply,hb x y,hs x y]
  have h₂ : Roots b (eliminate b s e f) := by
    intro d hd
    obtain ⟨v,hv⟩ := hr d hd
    refine ⟨v,?_⟩
    intro y hy
    rw [eliminate_apply,hy,hv _ hy,smul_zero,zero_smul,sub_zero]
  have h₃ : eliminate b s e f e = 0 := by
    apply LinearMap.ext
    intro y
    rw [eliminate_apply,comparison he f y,sub_self,LinearMap.zero_apply]
  exact ⟨e,f,hf,fun x y => sub_eq_zero.mp
    (saturation ha hb h₁ h₂ ⟨f,hf⟩ h₃ x y)⟩

end TangentRoots
