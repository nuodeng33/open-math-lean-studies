import ParityHistShadow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian

/-! Track the genuine derivative of every forward base map at fixed
initial radius. Composition uses the derivative on the incoming graph,
not merely the derivative with radius held constant at later steps. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

abbrev Base := ℝ × Plane
abbrev Slope := Base →L[ℝ] ℝ
abbrev Endo := Base →L[ℝ] Base
abbrev Tangent := Row →L[ℝ] Row

def graph (A : Slope) : Base →L[ℝ] Row := A.prod (.id ℝ Base)
def base (P : Tangent) (A : Slope) : Endo :=
  (ContinuousLinearMap.snd ℝ ℝ Base).comp (P.comp (graph A))

theorem det_mul (P H : Endo) : (P.comp H).det = P.det * H.det :=
  LinearMap.det_comp P.toLinearMap H.toLinearMap

theorem det_refl : (ContinuousLinearMap.id ℝ Base).det = 1 :=
  LinearMap.det_id

def run (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (v : Base) : ListOf n :=
  fun i => Fin.induction (motive := fun _ => Row) (r,v)
    (fun i u => image D (w i) u) i

theorem run_zero (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (v : Base) :
    run D w r v 0 = (r,v) := rfl

theorem run_succ (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (v : Base) (i : Fin n) :
    run D w r v i.succ = image D (w i) (run D w r v i.castSucc) := by
  simp only [run,Fin.induction_succ]

theorem run_path (h : path D w r s y z) (i : Fin (n+1)) :
    run D w r (z 0).2 i = z i := by
  induction i using Fin.induction with
  | zero => rw [run_zero,← h.2.1]
  | succ i hi => rw [run_succ,hi,h.2.2.2 i]

def baseMap (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (i : Fin (n+1)) : Base → Base :=
  fun v => (run D w r v i).2

def carries (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (v : Base)
    (i : Fin (n+1)) (A : Slope) (H : Endo) : Prop :=
  HasFDerivAt (fun t => run D w r t i) ((graph A).comp H) v

theorem carries_zero (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (v : Base) :
    carries D w r v 0 0 (.id ℝ Base) :=
  (hasFDerivAt_const r v).prodMk (hasFDerivAt_id v)

theorem carries_base {A : Slope} {H : Endo} {v : Base} {i : Fin (n+1)}
    (h : carries D w r v i A H) : HasFDerivAt (baseMap D w r i) H v :=
  HasFDerivAt.snd h

theorem carries_next {A A' : Slope} {H : Endo} {i : Fin n} {P : Tangent}
    (h : path D w r s y z) (ha : carries D w r (z 0).2 i.castSucc A H)
    (hd : HasFDerivAt (image D (w i)) P (z i.castSucc))
    (he : P.comp (graph A) = (graph A').comp (base P A)) :
    carries D w r (z 0).2 i.succ A' ((base P A).comp H) := by
  rw [←run_path h i.castSucc] at hd
  have hk := hd.comp (z 0).2 ha
  have e : P.comp ((graph A).comp H) = (graph A').comp ((base P A).comp H) :=
    congrArg (fun B : Base →L[ℝ] Row => B.comp H) he
  rw [e] at hk
  unfold carries
  simp only [run_succ]
  exact hk

end MAIS.CoinLine.Parity.History

