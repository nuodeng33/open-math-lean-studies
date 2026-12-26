module

public import RankCompetition.NR01.TransferTrace
public import RankCompetition.NR01.TransferUniform

/-! Boundary limits of normalized derivatives. In the source use the
unscaled values. Off the source divide each field by the height squared. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer

lemma trace_div_cancel {f g s : ℝ → ℝ} {A B : ℝ}
    (hs : ∀ t, 0 < t → s t ≠ 0)
    (hf : Trace (fun t => f t / s t) A) (hg : Trace (fun t => g t / s t) B)
    (hb : 0 < B) : Trace (fun t => f t / g t) (A/B) := by
  apply (hf.div hg hb.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (hs t ht) _ _

namespace Wave

structure Scaled (w : Wave) (x : ℝ) (s : ℝ → ℝ) (A v₀ : ℝ) : Prop where
  ne : ∀ t, 0 < t → s t ≠ 0
  pos : 0 < A
  f : Trace (fun t => w.F (x,t)/s t) A
  u : Trace (fun t => w.U (x,t)/s t) 0
  v : Trace (fun t => w.V (x,t)/s t) (A*v₀)
  a : Trace (fun t => w.X (x,t)/s t) 0
  b : Trace (fun t => w.Y (x,t)/s t) 0

variable {w : Wave} {x k A v₀ : ℝ} {s : ℝ → ℝ}

lemma Centered.off (h : w.Centered x 0 A) (hp : 0 < A) :
    w.Scaled x (fun t => t^2) A 1 := by
  refine ⟨fun t ht => by dsimp; positivity, hp, ?_,h.u,?_,h.a,h.b⟩
  · simpa using! h.f
  · simpa using! h.v

lemma remove_sq {f : ℝ → ℝ} (h : Trace (fun t => (f t - k)/t^2) A) :
    Trace f k := by
  have he : Trace (fun t => (f t - k)/t^2 * t^2 + k) k := by
    simpa using! (h.mul (trace_id.pow 2)).add_const k
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]

lemma Centered.on (h : w.Centered x k A) (hk : 0 < k) :
    w.Scaled x (fun _ => 1) k (-1) := by
  refine ⟨fun _ _ => one_ne_zero,hk,?_,?_,?_,?_,?_⟩
  · simpa using! remove_sq (f := fun t => w.F (x,t)) h.f
  · simp only [div_one]
    apply remove_sq (A := 0)
    simpa using! h.u
  · simp only [div_one,mul_neg_one]
    apply remove_sq (A := A)
    simpa using! h.v
  · simp only [div_one]
    apply remove_sq (A := 0)
    simpa using! h.a
  · simp only [div_one]
    apply remove_sq (A := 0)
    simpa using! h.b

lemma Scaled.angle (h : w.Scaled x s A v₀) :
    Trace (fun t => w.u (x,t)) 0 ∧ Trace (fun t => w.v (x,t)) v₀ := by
  constructor
  · simpa only [u, zero_div] using! trace_div_cancel (f := fun t => w.U (x,t))
      (g := fun t => w.F (x,t)) h.ne h.u h.f h.pos
  · simpa only [v, mul_div_cancel_left₀ _ h.pos.ne'] using!
      trace_div_cancel (f := fun t => w.V (x,t)) (g := fun t => w.F (x,t)) h.ne h.v h.f h.pos

lemma Scaled.params (h : w.Scaled x s A v₀) :
    Tendsto (fun t => w.params (x,t)) (𝓝[>] (0:ℝ)) (𝓝 ((0,v₀),(0,0))) := by
  obtain ⟨hu,hv⟩ := h.angle
  have ha : Trace (fun t => w.α (x,t)) 0 := by
    simpa [α] using! (trace_div_cancel (f := fun t => w.X (x,t))
      (g := fun t => w.F (x,t)) h.ne h.a h.f h.pos).sub (hu.pow 2)
  have hb : Trace (fun t => w.β (x,t)) 0 := by
    simpa [β] using! (trace_div_cancel (f := fun t => w.Y (x,t))
      (g := fun t => w.F (x,t)) h.ne h.b h.f h.pos).sub (hu.mul hv)
  exact (hu.prodMk_nhds hv).prodMk_nhds (ha.prodMk_nhds hb)

lemma Scaled.lt (h : w.Scaled x s A v₀) (hv : v₀^2 = 1)
    (hw : ∀ t, 0 < t → w.Solves (x,t)) :
    Trace (fun t => w.lt (x,t)) (18*v₀) := by
  have h₀ : coeffT ((0,v₀),(0,0)) = 18*v₀ := by
    simp [coeffT,Flux.boundary v₀ hv]
  rw [← h₀]
  apply (coeffT_cont.continuousAt.tendsto.comp h.params).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hw t ht).lt_eq.symm

end Wave

end RankCompetition.NR01.Transfer
