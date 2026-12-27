module

public import BCWire.Competition

/-! PAIR-CHARTS. The closure is invariant under nonzero scaling even for degree-dropping limits. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

def paths : Set Coefficients :=
  AScalar.outputs ∪ (BCScalar.outputs .B ∪ BCScalar.outputs .C)

lemma paths_closure : closure paths = closure unionImage := by
  rw [paths,unionImage,closure_union,closure_union,closure_union,closure_union,
    AScalar.closure_wire,raw_closure,raw_closure]
  rfl

lemma scalar_coeffs (a : ℝ) (P : ℝ[X]) :
    BCScalar.coeffs (a • P) = a • BCScalar.coeffs P := by
  have he : vec 32 (a • P) = a • vec 32 P := by
    funext i
    simp [vec,smul_eq_C_mul]
  rw [BCScalar.coeffs,he,map_smul]
  rfl

lemma paths_scale {y : Coefficients} (h : y ∈ paths) {a : ℝ} (ha : a ≠ 0) :
    a • y ∈ paths := by
  rcases h with ⟨P,hp,rfl⟩|⟨P,hp,rfl⟩|⟨P,hp,rfl⟩
  · have he := hp.affine ha 0
    rw [AScalar.act,taylor_zero] at he
    exact .inl ⟨_,he,(scalar_coeffs a P).symm⟩
  · have he := hp.affine ha 0
    rw [BCScalar.act,taylor_zero] at he
    exact .inr (.inl ⟨_,he,(scalar_coeffs a P).symm⟩)
  have he := hp.affine ha 0
  rw [BCScalar.act,taylor_zero] at he
  exact .inr (.inr ⟨_,he,(scalar_coeffs a P).symm⟩)

lemma closure_scale {y : Coefficients} (h : y ∈ closure unionImage) {a : ℝ} (ha : a ≠ 0) :
    a • y ∈ closure unionImage := by
  rw [←paths_closure] at h ⊢
  have hs : (fun x : Coefficients => a • x) '' paths ⊆ paths := by
    rintro _ ⟨x,hx,rfl⟩
    exact paths_scale hx ha
  exact closure_mono hs (image_closure_subset_closure_image (by fun_prop)
    (mem_image_of_mem _ h))

lemma zero_mem : (0 : Coefficients) ∈ closure unionImage := by
  obtain ⟨y,hy⟩ := nonempty_union
  have ht : Tendsto (fun a : ℝ => a • y) (𝓝[≠] 0) (𝓝 (0 : Coefficients)) := by
    simpa only [ContinuousWithinAt,zero_smul] using
      (show Continuous (fun a : ℝ => a • y) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact closure_scale (subset_closure hy) ha

end
end MultiplicationBudget.BCWire
