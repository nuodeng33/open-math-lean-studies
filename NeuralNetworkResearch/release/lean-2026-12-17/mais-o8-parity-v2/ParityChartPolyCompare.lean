import ParityChartPolyActual
import ParityChartPolyFold
import ParityHistArea

/-! Exact area identification: closed weak and original strict guard
dynamics differ only by iterated inverse images of null boundary lines. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

section Actual
variable {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)}

theorem actualIdealRow (A : ActualGuardSlab η b D openChoice)
    (m : OpenMasks b) (x : Plane) :
    History.image D m (0,s,x) = (0,s,D.F m (0,s,x)) := by
  have h := congrFun (A.image_eq m) (0,s,x)
  have h' := pair_at_zero A.eta_pos A.axis_basis (openChoice m) s x
  have he := h.trans h'
  have hr : (History.image D m (0,s,x)).1=0 := congrArg Prod.fst he
  have hs' : (History.image D m (0,s,x)).2.1=s := congrArg (fun z : History.Row => z.2.1) he
  exact Prod.ext hr (Prod.ext hs' rfl)

theorem zeroTail_run (A : ActualGuardSlab η b D openChoice)
    {n : ℕ} (w : Fin (n+1) → OpenMasks b) (x : Plane) (i : Fin (n+1)) :
    History.run D (Fin.tail w) 0 (s,D.F (w 0) (0,s,x)) i = History.run D w 0 (s,x) i.succ := by
  induction i using Fin.induction with
  | zero =>
    rw [run_zero]
    convert (actualIdealRow (s:=s) A (w 0) x).symm using 1
  | succ i hi =>
    rw [run_succ,hi]
    exact (run_succ D w 0 (s,x) i.succ).symm

def strictSlice (D : Dynamics (OpenMasks b)) (η : ℝ)
    (s : ℝ) (n : ℕ) : Set Plane := Prod.mk s ⁻¹' alive D (physicalGuards η b openChoice) 0 n

theorem strictSlice_sub (n : ℕ) : strictSlice D η s n ⊆ D.box := by
  intro x hx
  obtain ⟨w,hw,_⟩ := hx
  exact (hw 0).2.2

theorem strictSlice_zero (hs : s∈D.span) : strictSlice D η s 0=D.box := by
  ext x
  refine ⟨fun h => strictSlice_sub 0 h,fun h => ?_⟩
  refine ⟨Fin.elim0,fun i => ?_,fun i => Fin.elim0 i⟩
  have hi : i=0 := by apply Fin.ext; have h := i.isLt; omega
  rw [hi,run_zero]; exact ⟨⟨le_rfl,D.hR.le⟩,hs,h⟩

theorem strictSlice_succ (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (n : ℕ) (x : Plane) :
    x∈strictSlice D η s (n+1) ↔
      ∃ m : OpenMasks b, x∈D.box ∧ physicalGuards η b openChoice m (0,s,x) ∧
        D.F m (0,s,x) ∈ strictSlice D η s n := by
  constructor
  · rintro ⟨w,hw,hp⟩
    refine ⟨w 0,(hw 0).2.2,hp 0 (Nat.zero_le _),Fin.tail w,?_,?_⟩
    · intro i
      rw [zeroTail_run A w]
      exact hw _
    · intro i _
      rw [zeroTail_run A w]
      exact hp i.succ (Nat.zero_le _)
  · rintro ⟨m,hx,hp,w,hw,hg⟩
    let v : Fin (n+1) → OpenMasks b := Fin.cons m w
    have hz (i : Fin (n+1)) :
        History.run D w 0 (s,D.F m (0,s,x)) i = History.run D v 0 (s,x) i.succ := by
      simpa only [v,Fin.cons_zero,Fin.tail_cons] using zeroTail_run (s:=s) A v x i
    refine ⟨v,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨⟨le_rfl,D.hR.le⟩,hs,hx⟩
      · rw [←hz]; exact hw _
    · intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hp
      · change physicalGuards η b openChoice (w j) (History.run D v 0 (s,x) j.castSucc.succ)
        rw [←hz j.castSucc]
        exact hg j (Nat.zero_le _)

theorem actual_weak_iter_ae (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (hq : 0<qRay s) (hB : Convex ℝ D.box) (n : ℕ) :
    ∀ᵐ x : Plane ∂volume, x∈((actualWeakBlocks A hs hq hB).weakBack^[n]) D.box ↔
      x∈strictSlice D η s n := by
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun x => by rw [strictSlice_zero hs]; rfl
  | succ n IH =>
    let Q := actualWeakBlocks A hs hq hB
    have hI := Filter.eventually_all.mpr (fun m : OpenMasks b => proj_preimage_ae (Q.mat m) IH)
    filter_upwards [weakAgree_ae A.eta_pos A.axis_basis s,hI] with x hAg hStep
    rw [Function.iterate_succ_apply', WeakBlocks.weakBack,mem_iUnion,strictSlice_succ A hs]
    constructor
    · rintro ⟨m,⟨⟨hx,hp⟩,hy⟩,hK⟩
      refine ⟨m,hx,(hAg m).mp hp,?_⟩
      rw [←actualIdeal_eq A hs hq m hx]
      exact (hStep m (Q.positive m x ⟨⟨hx,hp⟩,hy⟩).ne').mp hK
    · rintro ⟨m,hx,hp,hy⟩
      have he := actualIdeal_eq A hs hq m hx
      rw [←he] at hy
      have hm : x∈Q.cell m := ⟨⟨hx,(hAg m).mpr hp⟩,strictSlice_sub n hy⟩
      exact ⟨m,hm,(hStep m (Q.positive m x hm).ne').mpr hy⟩

theorem actual_folded_area (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (hq : 0<qRay s) (hB : Convex ℝ D.box) {k : ℕ} (hk : 0<k) :
    PolySize.survivor ((actualWeakBlocks A hs hq hB).folded k) =
      History.idealArea D (physicalGuards η b openChoice) s := by
  let Q := actualWeakBlocks A hs hq hB
  rw [PolySize.survivor,Q.forever_folded hk,History.idealArea]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (actual_weak_iter_ae A hs hq hB)] with x hx
  apply propext
  change x ∈ (⋂ n, (Q.weakBack^[n]) Q.box) ↔ (s,x) ∈ History.forever D (physicalGuards η b openChoice) 0
  simp only [Set.mem_iInter,History.forever]
  exact forall_congr' hx

end Actual

#print axioms actual_folded_area


end MAIS.CoinLine.ParityChart
