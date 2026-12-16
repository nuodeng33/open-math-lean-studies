import ParityChartB1Walk
import ParityChartPrimeWeak

/-! Exact original branch inputs for the abstract B.2 no-cut and no-branch
obstructions. No dynamical valuation result is assumed or reproved here. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem pairedLetter_first {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (hk : 0 < k) : pairedLetter w 0=openChoice (w ⟨0,hk⟩) := by
  simpa only [Fin.val_mk,mul_zero] using pairedLetter_even w ⟨0,hk⟩

theorem intQ_difference (m n : Choice) :
    intQ m-intQ n=Length827Grid.D*intDot eActual (dgDifference m n) := by
  have h : intDot (dgForce m) eActual-intDot (dgForce n) eActual =
      intDot (dgForce m-dgForce n) eActual := by
    simp only [intDot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [intQ,intQ,h,dg_difference_eq]
  simp only [intDot,dgDifference,Prod.smul_mk,zsmul_eq_mul,Int.cast_id]
  ring

theorem actual_cut_two_starts {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (L : Local D) (hs : s∈D.span) {k : ℕ} {w : Fin k → OpenMasks b}
    {i : Site} (hi : H i=0)
    (hUnique : ∀ U V : Val.Vec ℝ, U.1=1 → V.1=1 →
      Val.OnCut (actualCut i) U → Val.OnCut (actualCut i) V →
      Val.OnCut (actualCut i) (Val.walk (actualZ s) (actualT η) intG intE (wordP w) (wordQ w) U (2*k)) →
      Val.OnCut (actualCut i) (Val.walk (actualZ s) (actualT η) intG intE (wordP w) (wordQ w) V (2*k)) → U=V)
    {x y : Plane} {z u : ListOf k}
    (hz : z 0=(0,s,x)) (ht : Trail D (relaxed b) (slab D) w z)
    (hu : u 0=(0,s,y)) (hv : Trail D (relaxed b) (slab D) w u)
    (hx : g (planeH b x) i=0) (hy : g (planeH b y) i=0)
    (hx' : g (planeH b (z (Fin.last k)).2.2) i=0)
    (hy' : g (planeH b (u (Fin.last k)).2.2) i=0) : x=y := by
  apply actualCoord_inj A.axis_basis 1
  exact hUnique _ _ rfl rfl
    ((actual_cut_iff A.axis_basis hi 1 x).mpr hx) ((actual_cut_iff A.axis_basis hi 1 y).mpr hy)
    ((actual_walk_cut A L hs hz ht hi).mpr hx') ((actual_walk_cut A L hs hu hv hi).mpr hy')

theorem original_two_loops_inputs {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (L : Local D) (hs : s∈D.span) {k l : ℕ} {w : Fin k → OpenMasks b} {u : Fin l → OpenMasks b}
    (hk : 0 < k) (hl : 0 < l) (hne : w ⟨0,hk⟩≠u ⟨0,hl⟩)
    {x : Plane} {z : ListOf k} {z' : ListOf l}
    (hz : z 0=(0,s,x)) (ht : Trail D (relaxed b) (slab D) w z)
    (hz' : z' 0=(0,s,x)) (ht' : Trail D (relaxed b) (slab D) u z')
    (hEnd : (z (Fin.last k)).2.2=x) (hEnd' : (z' (Fin.last l)).2.2=x) :
    let U := actualCoord b 1 x
    Val.Returns (actualZ s) (actualT η) intG intE (wordP w) (wordQ w) U (2*k) ∧
    Val.Returns (actualZ s) (actualT η) intG intE (wordP u) (wordQ u) U (2*l) ∧
    wordP w 1=wordP u 1 ∧ wordQ w 1=wordQ u 1 ∧
    (((wordP w 0-wordP u 0):ℤ):ℝ)*U.2.1/(intG:ℝ) +
      (((wordQ w 0-wordQ u 0):ℤ):ℝ)*U.2.2/(intE:ℝ)=0 ∧
    ∃ d : ℤ, wordQ w 0-wordQ u 0=Length827Grid.D*d ∧ (d:PR)≠0 := by
  have hm := (ht.2 ⟨0,hk⟩).1
  have hn := (ht'.2 ⟨0,hl⟩).1
  change relaxed b (w ⟨0,hk⟩) (z 0) at hm
  change relaxed b (u ⟨0,hl⟩) (z' 0) at hn
  rw [hz] at hm
  rw [hz'] at hn
  have h1 (w : Fin k → OpenMasks b) : pairedLetter w 1=Length827Bridge.full :=
    pairedLetter_odd w 0
  have h1' (u : Fin l → OpenMasks b) : pairedLetter u 1=Length827Bridge.full :=
    pairedLetter_odd u 0
  refine ⟨actual_trail_returns A L hs hz ht hEnd,actual_trail_returns A L hs hz' ht' hEnd',
    by rw [wordP,wordP,h1 w,h1' u],by rw [wordQ,wordQ,h1 w,h1' u], ?_,?_⟩
  · rw [wordP,wordP,wordQ,wordQ,pairedLetter_first w hk,pairedLetter_first u hl]
    exact first_weak_term_eq A.eta_pos A.axis_basis s x hm hn
  · rw [wordQ,wordQ,pairedLetter_first w hk,pairedLetter_first u hl]
    exact ⟨_,intQ_difference _ _,different_mask_eActual hne⟩

#print axioms actual_cut_two_starts
#print axioms original_two_loops_inputs


end MAIS.CoinLine.ParityChart
