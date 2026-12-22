module

public import StructureCompetition.PencilSelection.EndContinuity

/-!
# Existence of finite, widely separated marks at every admissible shift

At the root the rescaled last equation is affine with nonzero
slope. The center of the crossing is nonzero exactly when j is.
The same argument works inside any prescribed neighborhood.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem affine_crossing {f : Pair → ℝ} {a b m r : ℝ} {G : Pair → Prop}
    (hm : m ≠ 0) (hr : m*r+b = 0) (ha : ∀ y, f (a,y) = m*y+b)
    (hg : ∀ᶠ p in 𝓝 (a,r), ContinuousAt f p ∧ G p) :
    ∀ᶠ x in 𝓝 a, ∃ y, f (x,y) = 0 ∧ G (x,y) := by
  let g := fun p : Pair => (a+p.1,p.2)
  have hc : Continuous g := by unfold g; fun_prop
  have hh : Tendsto g (𝓝 (0,r)) (𝓝 (a,r)) := by simpa [g] using hc.tendsto (0,r)
  have hp := hh.eventually hg
  have hf : ∀ᶠ p in 𝓝 ((0:ℝ),r), ContinuousAt (f ∘ g) p :=
    hp.mono fun _ h => h.1.comp hc.continuousAt
  have he := persistent_crossing (G := G ∘ g) hm hr
    (fun y => by simpa [g] using ha y) hf (hp.mono fun _ h => h.2)
  have ht : Tendsto (fun x => x-a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 a)).sub_const a
  simpa [Function.comp,g] using ht.eventually he

def Chart.endSlope (D : Chart) (P : Prefix) (τ a : ℝ) :=
  P.h*(D.alpha P a)^2/(2*(a-τ))

def Chart.endRoot (D : Chart) (P : Prefix) (τ a : ℝ) :=
  -(D.j P a) / D.endSlope P τ a

variable {D : Chart} {P : Prefix} {a b τ : ℝ}

theorem GoodRoot.endSlope_ne (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) :
    D.endSlope P τ a ≠ 0 :=
  div_ne_zero (mul_ne_zero hh (pow_ne_zero _ h.alpha)) (mul_ne_zero two_ne_zero hd)

theorem GoodRoot.endRoot_ne (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) :
    D.endRoot P τ a ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr h.j) (h.endSlope_ne hh hd)

theorem GoodRoot.neighborhood (h : GoodRoot D P a) (hd : a-τ ≠ 0) (hb : b ≠ 0) (R : ℝ) :
    ∀ᶠ z : Pair in 𝓝 (a,b),
      ContinuousAt (fun u : Pair => D.remaining P τ u.1 u.2) z ∧
      (0 < (D.fiber P z.1).p →
        EndGuard D P τ z.1 z.2 ∧ R < |z.1-1/D.other P z.1 z.2|) := by
  let y := fun z : Pair => D.other P z.1 z.2
  have hy : Continuous y := other_continuous D P continuous_fst continuous_snd
  have hy₀ : y (a,b) = 0 := h.other_zero b
  have hk : Continuous (fun z : Pair => D.den P τ z.1 z.2) :=
    continuous_const.sub (continuous_const.mul hy)
  have hp : Continuous (fun z : Pair => (D.rev P (y z)).p) := (reverse_p _ _).comp hy
  have hw : ContinuousAt
      (fun z : Pair => wedge (D.fiber P z.1).b (D.rev P (y z)).b) (a,b) :=
    wedge_at ((fiber_b _ _).comp continuous_fst).continuousAt
      ((reverse_b _ _).comp hy).continuousAt
  have hsep : ContinuousAt (fun z : Pair => R*|y z|) (a,b) :=
    (continuous_const.mul hy.abs).continuousAt
  have hsep' : ContinuousAt (fun z : Pair => |z.1*y z-1|) (a,b) :=
    ((continuous_fst.mul hy).sub continuous_const).abs.continuousAt
  have hbound := hsep.eventually_lt hsep' (by simp [hy₀])
  have hw' := hw.eventually_ne (y := 0) (by rw [hy₀,reverse_at_zero]; exact h.det)
  have hp' : ∀ᶠ z : Pair in 𝓝 (a,b), 0 < (D.rev P (y z)).p :=
    continuousAt_const.eventually_lt hp.continuousAt
      (by rw [hy₀,reverse_at_zero]; exact one_pos)
  have hd' : ∀ᶠ z : Pair in 𝓝 (a,b), z.1-τ ≠ 0 :=
    (continuous_fst.sub continuous_const).continuousAt.eventually_ne hd
  have hk' : ∀ᶠ z : Pair in 𝓝 (a,b), D.den P τ z.1 z.2 ≠ 0 :=
    hk.continuousAt.eventually_ne (by rw [h.den_one]; exact one_ne_zero)
  have hb' : ∀ᶠ z : Pair in 𝓝 (a,b), z.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne hb
  filter_upwards [hd',hk',hw',hp',hb',hbound] with z hz he hw₁ hp₁ hb₁ hs
  refine ⟨end_continuous D P τ z hz he hp₁.ne' hw₁,fun he' => ?_⟩
  have h₀ : y z ≠ 0 := mul_ne_zero he'.ne' hb₁
  refine ⟨⟨hz,he,hw₁,he',hp₁,h₀⟩,?_⟩
  change R < |z.1-1/y z|
  rw [← mul_lt_mul_iff_left₀ (abs_pos.mpr h₀),← abs_mul,sub_mul,div_mul_cancel₀ _ h₀]
  exact hs

theorem GoodRoot.positive_near (h : GoodRoot D P a) :
    ∃ᶠ x in 𝓝 a, 0 < (D.fiber P x).p := by
  let k := 2*a+D.linear.p
  have hk : k ≠ 0 := h.simple
  have ht : Tendsto (fun t => a+k*t) (𝓝 (0:ℝ)) (𝓝 a) := by
    simpa only [mul_zero,add_zero,id_eq] using
      (tendsto_const_nhds (x := a)).add ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul k)
  intro hn
  obtain ⟨t,hp,hv⟩ := ((frequently_gt_nhds _).and_eventually (ht.eventually hn)).exists
  apply hv
  have he : (D.fiber P (a+k*t)).p = (D.fiber P a).p + k^2*t*(1+t) := by
    simp only [Chart.fiber,combineRows,Chart.top,k]
    ring
  rw [he,h.root,zero_add]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hk) hp) (by positivity)

end
end StructureCompetition.PencilSelection
