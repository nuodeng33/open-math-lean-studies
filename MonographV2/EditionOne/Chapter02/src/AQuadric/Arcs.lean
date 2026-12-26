module

public import AQuadric.Stationary
public import AQuadric.Differential
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A-QUADRIC-INFINITY. Every tangent vector is realized by an explicit arc on the quadric, including the axis intersection. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (d : Input 𝕜)
  {u w l U W L : 𝕜}

omit [CharZero 𝕜] in
lemma bend (r s t : 𝕜) (hr : r ≠ 0) :
    HasDerivAt (fun z => -(t*z^2)/(r+s*z)) 0 (0:𝕜) := by
  have h := hasDerivAt_id' (0:𝕜)
  have hd := (h.const_mul s).const_add r
  have he := (((h.pow 2).const_mul t).neg).div hd (by simpa using hr)
  simpa using! he

omit [CharZero 𝕜] in
lemma append_path {f : 𝕜 → 𝕜} (hf : HasDerivAt f 0 0) (u U A : 𝕜) :
    HasDerivAt (fun t => u+t*U+f t*A) U 0 := by
  simpa using! (((hasDerivAt_id' (0:𝕜)).mul_const U).const_add u).add (hf.mul_const A)

theorem tangent_arc (hd : d.disc ≠ 0) (h : d.constraint u w l = 0)
    (ht : d.tangent u w l U W L = 0) :
    ∃ a b c : 𝕜 → 𝕜, a 0 = u ∧ b 0 = w ∧ c 0 = l ∧
      HasDerivAt a U 0 ∧ HasDerivAt b W 0 ∧ HasDerivAt c L 0 ∧
      ∀ᶠ t in 𝓝 0, d.constraint (a t) (b t) (c t) = 0 := by
  obtain ⟨A,B,C,hv,hn⟩ := d.transverse hd h
  let r := d.tangent u w l A B C
  let s := 2*(U*B+W*A-d.T*L*C)
  let y := 2*U*W-d.T*L^2
  let f := fun t => -(y*t^2)/(r+s*t)
  have hf : f 0 = 0 := by simp [f]
  have hg : HasDerivAt f 0 0 := bend r s y hn
  refine ⟨fun t => u+t*U+f t*A,fun t => w+t*W+f t*B,fun t => l+t*L+f t*C,
    by simp [hf],by simp [hf],by simp [hf],
    append_path hg _ _ _,append_path hg _ _ _,append_path hg _ _ _,?_⟩
  have hx : ContinuousAt (fun t : 𝕜 => r+s*t) 0 :=
    (continuousAt_const.mul continuousAt_id).const_add r
  filter_upwards [hx.eventually_ne (by simpa using (show r ≠ 0 from hn))] with t he
  have hm : f t*(r+s*t) = -(y*t^2) := div_mul_cancel₀ _ he
  unfold r s y at hm
  unfold tangent normal at hm ht
  unfold constraint conic at h ⊢
  linear_combination h + t*ht + (f t)^2*hv + hm

def critical (u w l : 𝕜) :=
  d.constraint u w l = 0 ∧ ∀ a b c : 𝕜 → 𝕜, a 0 = u → b 0 = w → c 0 = l →
    DifferentiableAt 𝕜 a 0 → DifferentiableAt 𝕜 b 0 → DifferentiableAt 𝕜 c 0 →
    (∀ᶠ t in 𝓝 0, d.constraint (a t) (b t) (c t) = 0) →
      HasDerivAt (fun t => d.potential (a t) (b t) (c t)) 0 0

theorem critical_iff (hd : d.disc ≠ 0) :
    d.critical u w l ↔ d.stationary u w l := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨h,fun U W L ht => ?_⟩
    obtain ⟨a,b,c,hu,hw,hl,ha,hb,hk,he⟩ := d.tangent_arc hd h ht
    have h₁ := d.potential_path ha hb hk
    have h₂ := hc a b c hu hw hl ha.differentiableAt hb.differentiableAt hk.differentiableAt he
    rw [hu,hw,hl] at h₁
    exact h₁.unique h₂
  rintro ⟨h,hs⟩
  refine ⟨h,?_⟩
  intro a b c hu hw hl ha hb hk he
  have h₁ := d.constraint_path ha.hasDerivAt hb.hasDerivAt hk.hasDerivAt
  have h₂ := d.potential_path ha.hasDerivAt hb.hasDerivAt hk.hasDerivAt
  rw [hu,hw,hl] at h₁ h₂
  have hz := (hasDerivAt_const (0:𝕜) (0:𝕜)).congr_of_eventuallyEq he
  have hf := hs _ _ _ (h₁.unique hz)
  unfold flow at hf
  rwa [hf] at h₂

theorem critical_high (hd : d.disc ≠ 0) (hκ : d.κ ≠ 0) :
    d.critical u w l ↔ ∃! g, d.High ⟨u,w,l,g⟩ :=
  (d.critical_iff hd).trans (d.stationary_iff hκ hd)

end Input

end
end MultiplicationBudget.AQuadric
