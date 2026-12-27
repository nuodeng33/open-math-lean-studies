module

public import PolygonXC.Guard

/-! Apply the six local alternatives to the same matrix and row scaling rules
    as in the original comparison theorem. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC.Frame

open Blocks
variable {I K : Type} [LinearOrder I] [LinearOrder K]

/-- The planar dual without order reversal. -/
private def swapped (p : Axis I) : Axis I where
  x := p.s
  s := p.x
  y i := p.x i * p.s i - p.y i
  mx := p.ms
  ms := p.mx
  strict i j hij := by linarith only [p.strict j i (Ne.symm hij)]

private lemma swapped_slack (p : Axis I) (i j : I) : (swapped p).d i j = p.d j i := by
  unfold swapped Axis.d
  simp only
  ring

private lemma swapped_cap (q : Frame I K) (p : Axis I) (i : K) :
    q.cap (swapped p) i = q.cap p i := mul_comm _ _

private theorem swapped_price {q : Frame I K} {p : Axis I} {v : K → I}
    {C : K → K → ℝ} {W : K → ℝ} (h : q.Costs p v C) (hW : q.Law (swapped p) W) :
    Price (fun i j => C j i * q.cap p j / q.cap p i) := by
  apply hW.price
  · intro i j
    obtain ⟨a,ha,_,he⟩ := h.tight j i
    refine ⟨v i,a,h.inside _,ha,?_⟩
    rw [swapped_slack, swapped_cap, div_mul_cancel₀ _ (q.cap_pos p i).ne']
    exact h.upper ha he
  · intro i j l
    obtain ⟨a,ha,hj,h₁⟩ := h.tight j i
    obtain ⟨c,hc,_,h₂⟩ := h.tight l j
    refine ⟨v i,a,v j,c,h.inside _,ha,h.inside _,hc,?_,?_⟩
    · rwa [swapped_slack]
    simp only [swapped_slack, swapped_cap]
    apply (mul_le_mul_of_nonneg_left (h.upper hc h₂) (p.nn (v i) a)).trans_eq
    rw [← h₁]
    have hi := q.cap_pos p i
    have hj' := q.cap_pos p j
    field_simp

variable [Fintype K] (q : Frame I K) (p : Axis I) (v : K → I)

private theorem ready_scale (hv : ∀ i, q.Has i (v i))
    (d : Fin 3) (hg : ∀ i, Ready d (q.span p.x i) (q.span p.s i)) :
    q.Scaled p v := by
  obtain ⟨C,h⟩ := q.make_costs p v hv
  have goal : ∃ α : K → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
    by_cases hd : d = 0
    · have hu : ∀ i, Uniform (q.span p.x i) (q.span p.s i) := by
        simpa only [Ready, ite_eq_left hd] using hg
      exact price_scaling C h.pos h.diag h.up h.down (h.price (q.uniform_law p hu))
    by_cases he : d = 1
    · have hu : ∀ i, Skew (q.span p.x i) (q.span p.s i) := by
        simpa only [Ready, ite_eq_right hd, ite_eq_left he] using hg
      exact price_scaling C h.pos h.diag h.up h.down (h.price (q.skew_law p hu))
    · have hu : ∀ i, Skew (q.span p.s i) (q.span p.x i) := by
        simpa only [Ready, ite_eq_right hd, ite_eq_right he] using hg
      exact price_transpose C h.pos h.diag h.up h.down (q.cap p) (q.cap_pos p)
        (swapped_price h (q.skew_law (swapped p) hu))
  obtain ⟨α,hp,ha⟩ := goal
  refine ⟨α,hp,?_⟩
  intro i j a he
  calc
    _ ≤ C i j * α j * p.d (v i) a :=
      mul_le_mul_of_nonneg_right (ha i j) (p.nn _ _)
    _ = α j * (C i j * p.d (v i) a) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.valid _ _ _ he) (hp _).le

theorem suitable_scale (hv : ∀ i, q.Has i (v i))
    (d : Colour) (h : ∀ i, Suitable d (q.span p.x i) (q.span p.s i)) :
    q.Scaled p v := by
  rcases d with ⟨b,k⟩
  cases b with
  | false => exact q.ready_scale p v hv k h
  | true =>
    have hr : ∀ i, Ready k (q.rev.span p.mirror.x i) (q.rev.span p.mirror.s i) := by
      intro i
      have ex : q.rev.span p.mirror.x i = flip true (q.span p.x i) :=
        funext (fun a => q.rev_span p.x i a)
      have es : q.rev.span p.mirror.s i = flip true (q.span p.s i) :=
        funext (fun a => q.rev_span p.s i a)
      rw [ex,es]
      exact h i
    obtain ⟨α,hp,ha⟩ := q.rev.ready_scale p.mirror v
      (fun i => (q.rev_has _ _).mpr (hv i)) k hr
    refine ⟨α,hp,?_⟩
    intro i j a he
    have h' : q.rev.EndAt i a := by
      rcases he with he|he
      · exact Or.inr he
      · exact Or.inl he
    have hc := ha i j a h'
    have ed (x y : I) : p.mirror.d x y = p.d x y := p.mirror_d x y
    rw [ed,ed] at hc
    exact hc

end PolygonXC.Frame
