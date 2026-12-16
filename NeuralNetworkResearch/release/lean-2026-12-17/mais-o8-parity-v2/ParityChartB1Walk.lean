import ParityChartB1Cuts
import ParityChartPolyCompare

/-! Paths of the original relaxed pointwise dynamics are exactly the B.2
matrix walks at even times, up to an explicitly positive normalization. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

def pairedLetter {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (j : ℕ) : Choice :=
  if j%2=0 then
    if h : j/2<k then openChoice (w ⟨j/2,h⟩) else Length827Bridge.full
  else Length827Bridge.full

theorem pairedLetter_even {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (i : Fin k) :
    pairedLetter w (2*i.val)=openChoice (w i) := by
  rw [pairedLetter,if_pos (by omega : (2*i.val)%2=0),
    show (2*i.val)/2=i.val by omega,dif_pos i.isLt]

theorem pairedLetter_odd {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (w : Fin k → OpenMasks b) (i : ℕ) :
    pairedLetter w (2*i+1)=Length827Bridge.full := by
  rw [pairedLetter,if_neg (by omega : ¬(2*i+1)%2=0)]

def wordP {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ} (w : Fin k → OpenMasks b) (j : ℕ) :=
  intP (pairedLetter w j)
def wordQ {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ} (w : Fin k → OpenMasks b) (j : ℕ) :=
  intQ (pairedLetter w j)
def actualWalk {b : OrthonormalBasis (Fin 3) ℝ E3} {k : ℕ}
    (η s : ℝ) (w : Fin k → OpenMasks b) (x : Plane) :=
  Val.walk (actualZ s) (actualT η) intG intE (wordP w) (wordQ w) (actualCoord b 1 x)

theorem actual_pair_val_step {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (hs : s∈D.span) (m : OpenMasks b) {x : Plane} (hx : x∈D.box) :
    ∃ c : ℝ, 0<c ∧ Val.step (actualZ s) (actualT η) intG intE (intP Length827Bridge.full) (intQ Length827Bridge.full)
      (Val.step (actualZ s) (actualT η) intG intE (intP (openChoice m)) (intQ (openChoice m)) (actualCoord b 1 x))=
      c • actualCoord b 1 (D.F m (0,s,x)) := by
  let y := idealStep η b (openChoice m) 1 s x
  let r := idealRate η b (openChoice m) 1 s x
  let t := idealRate η b Length827Bridge.full (-1) s y
  have h := actualIdealReady A hs m hx
  have hr : 0<r := h.1
  have ht : 0<t := h.2
  have hF := congrArg (fun z : History.Row => z.2.2) (congrFun (A.image_eq m) (0,s,x))
  have hz : D.F m (0,s,x) = idealStep η b Length827Bridge.full (-1) s y := by
    change D.F m (0,s,x)=(orthoPair η b (openChoice m) (0,s,x)).2.2 at hF
    rw [hF,pair_at_zero A.eta_pos A.axis_basis]
  have h₁ : Val.step (actualZ s) (actualT η) intG intE (intP (openChoice m)) (intQ (openChoice m)) (actualCoord b 1 x)=
      r • actualCoord b (-1) y :=
    actual_half_step A.eta_pos A.axis_basis (openChoice m) (by norm_num : (1:ℝ)^2=1) s x hr.ne'
  have h₂ : Val.step (actualZ s) (actualT η) intG intE (intP Length827Bridge.full) (intQ Length827Bridge.full)
      (actualCoord b (-1) y)=t • actualCoord b 1 (idealStep η b Length827Bridge.full (-1) s y) := by
    simpa only [neg_neg] using actual_half_step A.eta_pos A.axis_basis Length827Bridge.full
      (by norm_num : (-1:ℝ)^2=1) s y ht.ne'
  refine ⟨r*t,mul_pos hr ht,?_⟩
  rw [h₁,val_step_smul,h₂,smul_smul,hz]

theorem actual_trail_walk {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (L : Local D) (hs : s∈D.span) {k : ℕ} {w : Fin k → OpenMasks b}
    {z : ListOf k} {x : Plane} (hz : z 0=(0,s,x)) (ht : Trail D (relaxed b) (slab D) w z)
    (i : Fin (k+1)) : ∃ c : ℝ, 0<c ∧ actualWalk η s w x (2*i.val)=c • actualCoord b 1 (z i).2.2 := by
  have hRow (j : Fin (k+1)) : z j=(0,s,(z j).2.2) := by
    obtain ⟨h₁,h₂⟩ := point_axis_det L ht hz j
    exact Prod.ext h₁ (Prod.ext h₂ rfl)
  induction i using Fin.induction with
  | zero => refine ⟨1,zero_lt_one,?_⟩; simp [actualWalk,Val.walk,hz]
  | succ i IH =>
    obtain ⟨c,hc,hI⟩ := IH
    let y := (z i.castSucc).2.2
    have hY : y∈D.box := (ht.1 i.castSucc).2.2
    obtain ⟨d,hd,hD⟩ := actual_pair_val_step A hs (w i) hY
    have hF : (z i.succ).2.2=D.F (w i) (0,s,y) := by
      have h := congrArg (fun w : History.Row => w.2.2) (ht.2 i).2
      change (z i.succ).2.2=D.F (w i) (z i.castSucc) at h
      rw [h,hRow i.castSucc]
    have hStep : actualWalk η s w x (2*i.succ.val) =
        Val.step (actualZ s) (actualT η) intG intE (intP Length827Bridge.full) (intQ Length827Bridge.full)
          (Val.step (actualZ s) (actualT η) intG intE (intP (openChoice (w i))) (intQ (openChoice (w i)))
            (actualWalk η s w x (2*i.val))) := by
      rw [show 2*i.succ.val=2*i.val+1+1 by simp; omega]
      change Val.walk (actualZ s) (actualT η) intG intE (wordP w) (wordQ w)
        (actualCoord b 1 x) (2*i.val+1+1)=_
      rw [Val.walk,Val.walk]
      rw [wordP,wordQ,pairedLetter_odd,wordP,wordQ,pairedLetter_even]
      rfl
    refine ⟨c*d,mul_pos hc hd,?_⟩
    rw [hStep,show actualWalk η s w x (2*i.val)=c•actualCoord b 1 y from hI,
      val_step_smul,val_step_smul,hD,smul_smul,hF]

theorem actual_trail_returns {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (L : Local D) (hs : s∈D.span) {k : ℕ} {w : Fin k → OpenMasks b}
    {z : ListOf k} {x : Plane} (hz : z 0=(0,s,x)) (ht : Trail D (relaxed b) (slab D) w z)
    (hEnd : (z (Fin.last k)).2.2=x) :
    Val.Returns (actualZ s) (actualT η) intG intE (wordP w) (wordQ w) (actualCoord b 1 x) (2*k) := by
  obtain ⟨r,hr,he⟩ := actual_trail_walk A L hs hz ht (Fin.last k)
  exact ⟨r,by simpa only [actualWalk,Fin.val_last,hEnd] using he⟩

theorem actual_walk_cut {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (L : Local D) (hs : s∈D.span) {k : ℕ} {w : Fin k → OpenMasks b}
    {z : ListOf k} {x : Plane} (hz : z 0=(0,s,x)) (ht : Trail D (relaxed b) (slab D) w z)
    {i : Site} (hi : H i=0) :
    Val.OnCut (actualCut i) (actualWalk η s w x (2*k)) ↔
      g (planeH b (z (Fin.last k)).2.2) i=0 := by
  obtain ⟨r,hr,he⟩ := actual_trail_walk A L hs hz ht (Fin.last k)
  rw [Fin.val_last] at he
  rw [he,←actual_cut_iff A.axis_basis hi 1,Val.OnCut,Val.OnCut]
  simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  rw [mul_left_comm (actualCut i) r, mul_right_inj' hr.ne']

#print axioms actual_trail_walk
#print axioms actual_trail_returns
#print axioms actual_walk_cut


end MAIS.CoinLine.ParityChart
