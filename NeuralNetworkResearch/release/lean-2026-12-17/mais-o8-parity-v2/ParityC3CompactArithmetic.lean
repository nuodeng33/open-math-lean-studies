import ParityC3CompactData

noncomputable section
namespace MAIS.CoinLine.ParityChart.CompactC3
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s s₀ s₁ ρ t d M : ℝ} {k : ℕ}
theorem point_arc (B : Data η b X s₀ s₁ ρ) (x : Plane) (w : Fin k → OpenMasks b)
    (hw : w∈pointWords B.D (relaxed b) k (0,s,x)) :
    History.Arc B.D (relaxed b) s w (History.run B.D w 0 (s,x)) := by
  obtain ⟨z,ht,hz⟩ := (Finset.mem_filter.mp hw).2
  have he : z = History.run B.D w 0 (s,x) := by
    funext i
    induction i using Fin.induction with
    | zero => exact hz
    | succ i ih => rw [(ht.2 i).2,History.run_succ,ih]
  rw [←he]
  exact ⟨ht,point_axis_det B.good ht hz⟩

private theorem arc_row {b : OrthonormalBasis (Fin 3) ℝ E3} {s : ℝ}
    {D : Dynamics (OpenMasks b)} {k : ℕ} {w : Fin k → OpenMasks b}
    {z : ListOf k} (h : Arc D (relaxed b) s w z) (i : Fin (k+1)) :
    z i=(0,s,(z i).2.2) :=
  Prod.ext (h.2 i).1 (Prod.ext (h.2 i).2 rfl)

theorem finite_obstructions_of_actual_criteria
    (hCut : Val.CutCriterion actualT) (hLoop : Val.LoopCriterion actualT) :
    ∀ (b : OrthonormalBasis (Fin 3) ℝ E3) (k N : ℕ), 0<k → 0<N →
    ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ {X s₀ s₁ ρ : ℝ} (B : Data η b X s₀ s₁ ρ) (s : ℝ),
      s∈B.D.span → CutClaim B.D (relaxed b) s (posCut b) k ∧ LoopClaim B.D (relaxed b) s N := by
  intro b k N hk hn
  filter_upwards [actual_cut_eventually hCut b k,actual_loop_eventually hLoop b N] with η hc hl hη X s₀ s₁ ρ B s hs'
  constructor
  · intro j hj hjk w i z u hz hu h₀ h₁ h₂ h₃
    have he := hc ⟨j,hjk⟩ w i hj h₀.1 hη
    have hxy := actual_cut_two_starts B.guardData B.good hs' h₀.1
      (fun p q hp hq h₁ h₂ h₃ h₄ => he _ _ _ h₁ h₂ hp hq h₃ h₄)
      (arc_row hz 0) hz.1 (arc_row hu 0) hu.1 h₀.2 h₂.2 h₁.2 h₃.2
    exact (arc_row hz 0).trans ((congrArg (fun x : Plane => ((0,s,x):History.Row)) hxy).trans
      (arc_row hu 0).symm)
  · intro y a a' ha ha'
    by_contra hne
    obtain ⟨j,hj,w,z,hjN,hz,hz₀,hz₁,hfirst⟩ := ha
    obtain ⟨l,hlp,u,v,hlN,hv,hv₀,hv₁,hfirst'⟩ := ha'
    let x := y.2.2
    have h0 : z 0=(0,s,x) := by rw [arc_row hz 0,hz₀]
    have h0' : v 0=(0,s,x) := by rw [arc_row hv 0,hv₀]
    have hEnd : (z (Fin.last j)).2.2=x := by rw [hz₁]
    have hEnd' : (v (Fin.last l)).2.2=x := by rw [hv₁]
    have hf : w ⟨0,hj⟩ ≠ u ⟨0,hlp⟩ := by rwa [hfirst,hfirst']
    have hwY : relaxed b a y := by
      rw [←hz₀,←hfirst]
      exact (hz.1.2 ⟨0,hj⟩).1
    have huY : relaxed b a' y := by
      rw [←hv₀,←hfirst']
      exact (hv.1.2 ⟨0,hlp⟩).1
    obtain ⟨i,hi,hcut⟩ := relaxed_cut y a a' hwY huY hne
    obtain ⟨hR,hR',_,_,hEq,_⟩ := original_two_loops_inputs B.guardData B.good hs'
      hj hlp hf h0 hz.1 h0' hv.1 hEnd hEnd'
    exact hl ⟨j,Nat.lt_succ_of_le hjN⟩ ⟨l,Nat.lt_succ_of_le hlN⟩ w u i hj hlp hi hf hη _ _
      hEq ((actual_cut_iff B.guardData.axis_basis hi 1 x).mpr hcut) rfl hR hR'

theorem actual_few_words (b : OrthonormalBasis (Fin 3) ℝ E3) (hb : b 0=unitAxis)
    {E : ℝ} (he : 1<E) :
    ∃ n : ℕ, 0<n ∧ 49≤E^n ∧
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ {X s₀ s₁ ρ : ℝ} (B : Data η b X s₀ s₁ ρ)
        (s : ℝ), s∈B.D.span → ∀ x∈B.D.box,
          ((pointWords B.D (relaxed b) n (0,s,x)).card : ℝ) ≤ E^n := by
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  letI : Nonempty Site := ⟨(⟨0,by decide⟩,⟨0,by decide⟩)⟩
  obtain ⟨r,k,N,hrk,hk,hN,h49,he'⟩ := choose_sparse_code he (Fintype.card (OpenMasks b))
    (fun l => Fintype.card (cutKeys (OpenMasks b) Site l)) (Fintype.card Site)
  have hpos := Nat.mul_pos hk hN
  have H := finite_obstructions_of_actual_criteria (Val.cut_criterion actualT_tendsto actualT_ne)
    (Val.loop_criterion actualT_tendsto actualT_ne) b k (k*N) hk hpos
  refine ⟨k*N,hpos,h49,?_⟩
  filter_upwards [H] with η ht
  intro hη X s₀ s₁ ρ B s hs x hx
  obtain ⟨hc,hl⟩ := ht hη B s hs
  have hkt := obstruction_keys hl hc relaxed_cut (point_arc (s:=s) B x)
  exact le_of_mul_le_mul_right ((keyed_count hk hkt hrk).trans he')
    (pow_pos (zero_lt_one.trans_le hrk) _)

#print axioms finite_obstructions_of_actual_criteria
#print axioms actual_few_words

end MAIS.CoinLine.ParityChart.CompactC3
end
