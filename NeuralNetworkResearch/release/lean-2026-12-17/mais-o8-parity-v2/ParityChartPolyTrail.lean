import ParityChartPolyCompare

/-! The folded C.5 is indexed by exactly the same finite word and original
zero-radius path that the Appendix B.6 local multiplicity bounds. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem zero_run_lasts {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    {n : ℕ} (w : Fin n → OpenMasks b) (x : Plane) (i : Fin (n+1)) :
    History.run D w 0 (s,x) i = (0,s,(History.run D w 0 (s,x) i).2.2) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    have h := run_succ D w 0 (s,x) i
    rw [hi,actualIdealRow A] at h
    have hr : (History.run D w 0 (s,x) i.succ).1=0 := congrArg Prod.fst h
    have hs' : (History.run D w 0 (s,x) i.succ).2.1=s := congrArg (fun u : History.Row => u.2.1) h
    exact Prod.ext hr (Prod.ext hs' rfl)

theorem actual_folded_cell {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (hq : 0<qRay s) (hB : Convex ℝ D.box) {n : ℕ} (w : Fin n → OpenMasks b) (x : Plane) :
    x∈((actualWeakBlocks A hs hq hB).folded n).cell w ↔
      (∀ i, History.run D w 0 (s,x) i ∈ slab D) ∧
      ∀ i : Fin n, weakGuard b (openChoice (w i)) (History.run D w 0 (s,x) i.castSucc).2.2 := by
  let Q := actualWeakBlocks A hs hq hB
  change x∈Q.wordCell (List.ofFn w) ↔ _
  induction n generalizing x with
  | zero =>
    simp only [List.ofFn_zero,WeakBlocks.wordCell,IsEmpty.forall_iff,and_true]
    refine ⟨fun hx i => ?_,fun h => (h 0).2.2⟩
    have hi : i=0 := by apply Fin.ext; have hi := i.isLt; omega
    rw [hi]
    exact ⟨⟨le_rfl,D.hR.le⟩,hs,hx⟩
  | succ n IH =>
    rw [List.ofFn_succ]
    change x∈actualWeakCell D η hq (w 0) ∧ Q.move (w 0) x∈Q.wordCell (List.ofFn (Fin.tail w)) ↔ _
    have h (x : Plane) (hx : x∈D.box) : Q.move (w 0) x = D.F (w 0) (0,s,x) :=
      actualIdeal_eq A hs hq (w 0) hx
    constructor
    · rintro ⟨⟨⟨hx,hp⟩,hY⟩,hW⟩
      rw [h x hx] at hW
      obtain ⟨hT,hG⟩ := (IH (Fin.tail w) _).mp hW
      refine ⟨?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨⟨le_rfl,D.hR.le⟩,hs,hx⟩
        · rw [←zeroTail_run (s:=s) A w];exact hT _
      · intro i
        refine Fin.cases hp (fun j => ?_) i
        change weakGuard b (openChoice (Fin.tail w j)) (History.run D w 0 (s,x) j.castSucc.succ).2.2
        rw [←zeroTail_run (s:=s) A w x j.castSucc]
        exact hG j
    · rintro ⟨hR,hG⟩
      have hx : x∈D.box := (hR 0).2.2
      have hp := hG 0
      have hY : D.F (w 0) (0,s,x)∈D.box := by
        have hh := hR (Fin.succ (0:Fin (n+1)))
        rw [←zeroTail_run (s:=s) A w] at hh
        exact hh.2.2
      refine ⟨⟨⟨hx,hp⟩,?_⟩,?_⟩
      · change Q.move (w 0) x∈D.box
        rwa [h x hx]
      · rw [h x hx]
        apply (IH (Fin.tail w) _).mpr
        refine ⟨fun j => ?_,fun j => ?_⟩
        · rw [zeroTail_run (s:=s) A w];exact hR _
        · rw [zeroTail_run (s:=s) A w];exact hG j.succ

#print axioms actual_folded_cell


end MAIS.CoinLine.ParityChart
