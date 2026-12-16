import MAISO4Lower
import MAISO4CompactChart
/-! # Convergence on any compact optimizer subsequence -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

structure Approach (q : ℝ) (r : ℕ → ℝ) (x : ℕ → Chart) (p : Chart) : Prop where
  toCap : Tendsto r atTop small
  toPoint : Tendsto x atTop (𝓝 p)
  hyp : ∀ i, Sample q (r i) (x i)

variable {q K : ℝ} {r : ℕ → ℝ} {x : ℕ → Chart} {p : Chart}

theorem extract {t : ℝ → Prop} (h : Admissible q K) (ht : ∃ᶠ r in small, t r) :
    ∃ r x p, Approach q r x p ∧ ∀ i, t (r i) := by
  obtain ⟨r,hr,hh⟩ := exists_seq_forall_of_frequently
    (ht.and_eventually (sample_exists h))
  choose x hx using (fun i => (hh i).2)
  let C := fun _ : Fin 9 => 10*boxR q
  have he : ∀ i, x i ∈ Icc (-C) C := fun i =>
      ⟨fun j => (abs_le.mp ((hx i).bounded h j)).1,fun j => (abs_le.mp ((hx i).bounded h j)).2⟩
  obtain ⟨p,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq he
  exact ⟨r ∘ φ,x ∘ φ,p,⟨hr.comp hφ.tendsto_atTop,hc,fun i => hx (φ i)⟩,fun i => (hh (φ i)).1⟩

theorem Approach.zero (t : Approach q r x p) : Tendsto r atTop (𝓝 0) :=
  tend_q.comp t.toCap

theorem Approach.coordinate (t : Approach q r x p) (j : Fin 9) :
    Tendsto (fun i => r i*x i j) atTop (𝓝 0) := by
  simpa using t.zero.mul (tendsto_pi_nhds.mp t.toPoint j)

theorem Approach.inside (h : Admissible q K) (t : Approach q r x p) :
    ∀ᶠ i in atTop, Interior q (r i) (x i) := by
  have ha (v : ℝ) (j : Fin 9) : Tendsto (fun i => v+r i*x i j) atTop (𝓝 v) := by
    simpa using (t.coordinate j).const_add v
  have he := h.neighborhood (ha (A q) 0) (ha (-A q) 2) (ha (B q) 3) (t.coordinate 5)
  have hf := h.neighborhood (ha (A q) 1) (ha (-A q) 2) (ha (B q) 4) (t.coordinate 6)
  have hu := ((((t.coordinate 7).abs).add (t.coordinate 8).abs).add (t.coordinate 5).abs).add
    (t.coordinate 6).abs
  simp only [abs_zero,add_zero] at hu
  exact he.and (hf.and (hu.eventually (gt_mem_nhds zero_lt_one)))

theorem Approach.capshift (t : Approach q r x p) :
    aperture p = 0 := by
  have ht : Tendsto (fun i => aperture (x i)) atTop (𝓝 (aperture p)) :=
    (show Continuous aperture by unfold aperture;fun_prop).continuousAt.tendsto.comp t.toPoint
  have hu : Tendsto (fun i => radii (x i)) atTop (𝓝 (radii p)) :=
    (show Continuous radii by unfold radii gapSum;fun_prop).continuousAt.tendsto.comp t.toPoint
  have he := le_of_tendsto_of_tendsto ht (t.zero.mul hu)
    (Eventually.of_forall (fun i => (t.hyp i).hi))
  rw [zero_mul] at he
  exact le_antisymm he (ge_of_tendsto ht (Eventually.of_forall (fun i => (t.hyp i).lo)))

set_option maxHeartbeats 650000 in
theorem Approach.capshift_limit (t : Approach q r x p) :
    Tendsto (fun i => capCorrection q (r i) (x i)) atTop (𝓝 (capCorrection q 0 p)) := by
  have hc : Continuous (fun z : ℝ × Chart => capCorrection q z.1 z.2) := by
    unfold capCorrection diagProd bend
    fun_prop
  simpa only [Function.comp_def] using (hc.tendsto (0,p)).comp (t.zero.prodMk_nhds t.toPoint)

set_option maxHeartbeats 500000 in
theorem Approach.feasible (h : Admissible q K) (t : Approach q r x p) :
    A q/2 ≤ mag (p 5) (p 6)^2 := by
  have hc : Continuous (fun z : Chart => mag (z 5) (z 6)^2) := by unfold mag;fun_prop
  have he : A q/2*(1+0)+0*capCorrection q 0 p ≤ mag (p 5) (p 6)^2 := by
    refine le_of_tendsto_of_tendsto
     ((((t.coordinate 7).const_add 1).const_mul (A q/2)).add (t.zero.mul t.capshift_limit))
     ((hc.tendsto p).comp t.toPoint)
     ?_
    exact Eventually.of_forall (fun i => (t.hyp i).magnitude h)
  simpa using he

#print axioms extract
#print axioms Approach.feasible

end
end MAIS.O4.Endpoint
