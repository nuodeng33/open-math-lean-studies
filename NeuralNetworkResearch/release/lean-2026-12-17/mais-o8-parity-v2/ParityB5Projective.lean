import ParityChartB1Finite
import ParityValRepeat

/-! The B.1 family for arbitrary real curvature, independent of the
physical aperture. Closed guards are exactly the weak tied tests. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart.B5
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {b : OrthonormalBasis (Fin 3) ℝ E3} {η ζ : ℝ}

def readout (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (x : Plane) : ℝ :=
  ζ*σ + sideScale η^2 * ⟪planeE b (fixedGradient b m),planeE b x⟫

def radius (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (x : Plane) : ℝ := (-σ)*readout η ζ b m σ x

def half (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (x : Plane) : Plane :=
  (radius η ζ b m σ x)⁻¹ • (x + σ • fixedGradient b m)

def next (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : OpenMasks b) (x : Plane) : Plane :=
  half η ζ b Length827Bridge.full (-1) (half η ζ b (openChoice m) 1 x)

def guards (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : OpenMasks b) (u : History.Row) : Prop :=
  u.1=0 ∧ relaxed b m u ∧ 0 < radius η ζ b (openChoice m) 1 u.2.2 ∧
    0 < radius η ζ b Length827Bridge.full (-1) (half η ζ b (openChoice m) 1 u.2.2)

def boxMap (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set Plane) (hK : IsCompact K) :
    Dynamics (OpenMasks b) where
  box := K
  compact := hK
  span := {0}
  R := 1
  hR := zero_lt_one
  rad := fun _ _ => 0
  drift := fun _ _ => 0
  F := fun a u => next η ζ b a u.2.2
  inv := fun _ _ => 0
  ρ := 0
  hρ := le_rfl
  hρ1 := zero_lt_one
  A := 0
  hA := le_rfl
  θ := 1
  ht := zero_lt_one
  w := 1
  hw := zero_lt_one
  k := 0
  hk := zero_lt_one

/-- Comparison of the physical projective half-map with the integer
matrix (B.2). The signed projective denominator is part of the model. -/
theorem half_val (hη : 0<η) (hb : b 0=unitAxis) (m : Choice)
    {σ : ℝ} (hσ : σ^2=1) (x : Plane) (hR : radius η ζ b m σ x≠0) :
    Val.step ζ (actualT η) intG intE (intP m) (intQ m) (actualCoord b σ x) =
      radius η ζ b m σ x • actualCoord b (-σ) (half η ζ b m σ x) := by
  have hh : radius η ζ b m σ x • (hiddenD • planeH b (half η ζ b m σ x)) =
      hiddenD • planeH b x+σ • intToHidden (dgForce m) := by
    rw [half,planeH_smul,smul_comm hiddenD _,smul_smul,mul_inv_cancel₀ hR,one_smul,
      planeH_add,smul_add,planeH_smul,smul_comm hiddenD σ,
      show hiddenD • planeH b (fixedGradient b m) = _ from physical_int_gradient hη hb m]
  have hv : dot vHidden (hiddenD • planeH b x)=0 := by rw [dot_smulR,v_perp_planeH hb,mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ζ*σ + actualT η*((intP m:ℝ)*coordB (hiddenD • planeH b x)/(intG:ℝ)+
        (intQ m:ℝ)*coordC (hiddenD • planeH b x)/(intE:ℝ)) = radius η ζ b m σ x*(-σ)
    have hr : radius η ζ b m σ x*(-σ) = readout η ζ b m σ x := by
      unfold radius
      calc
        _ = σ^2 * readout η ζ b m σ x := by ring
        _ = _ := by rw [hσ,one_mul]
    rw [hr,←dg_dot_coord m hv,scaled_pairing_original hη hb,actualT,readout]
    field_simp [hiddenD_ne]
  · have hB := congrArg (dot gHidden) hh
    change dot gHidden (radius η ζ b m σ x • (hiddenD • planeH b (half η ζ b m σ x))) = _ at hB
    rw [dot_smulR,dot_addR,dot_smulR gHidden _ σ,dot_commR gHidden (intToHidden _),gHidden,dot_intToHidden] at hB
    change _ + (intP m:ℝ)*σ=_
    rw [mul_comm (intP m:ℝ)]
    exact hB.symm
  · have hC := congrArg (dot eHidden) hh
    change dot eHidden (radius η ζ b m σ x • (hiddenD • planeH b (half η ζ b m σ x))) = _ at hC
    rw [dot_smulR,dot_addR,dot_smulR eHidden _ σ,dot_commR eHidden (intToHidden _),eHidden,dot_intToHidden] at hC
    change _ + (intQ m:ℝ)*σ=_
    rw [mul_comm (intQ m:ℝ)]
    exact hC.symm

theorem step_smul (ζ t : ℝ) (m : Choice) (k : ℝ) (x : Val.Vec ℝ) :
    Val.step ζ t intG intE (intP m) (intQ m) (k • x) =
      k • Val.step ζ t intG intE (intP m) (intQ m) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Val.step,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv] <;> ring

def walk (η ζ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) {k : ℕ}
    (w : Fin k → OpenMasks b) (x : Plane) :=
  Val.walk ζ (actualT η) intG intE (wordP w) (wordQ w) (actualCoord b 1 x)

theorem trail_walk (hη : 0<η) (hb : b 0=unitAxis) {K : Set Plane} {hK : IsCompact K} {k : ℕ}
    {w : Fin k → OpenMasks b} {z : ListOf k}
    (ht : Trail (boxMap η ζ b K hK) (guards η ζ b) (slab (boxMap η ζ b K hK)) w z)
    (i : Fin (k+1)) :
    ∃ c : ℝ, 0<c ∧ walk η ζ b w (z 0).2.2 (2*i.val)=c • actualCoord b 1 (z i).2.2 := by
  induction i using Fin.induction with
  | zero => refine ⟨1,zero_lt_one,?_⟩; simp [walk,Val.walk]
  | succ i IH =>
    obtain ⟨c,hc,hI⟩ := IH
    let y := (z i.castSucc).2.2
    have hF : (z i.succ).2.2=next η ζ b (w i) y := by
      rw [(ht.2 i).2]
      rfl
    have hStep : walk η ζ b w (z 0).2.2 (2*i.succ.val) =
        Val.step ζ (actualT η) intG intE (intP Length827Bridge.full) (intQ Length827Bridge.full)
          (Val.step ζ (actualT η) intG intE (intP (openChoice (w i))) (intQ (openChoice (w i)))
            (walk η ζ b w (z 0).2.2 (2*i.val))) := by
      rw [show 2*i.succ.val=2*i.val+1+1 by simp; omega]
      change Val.walk ζ (actualT η) intG intE (wordP w) (wordQ w)
        (actualCoord b 1 (z 0).2.2) (2*i.val+1+1)=_
      rw [Val.walk,Val.walk,wordP,wordQ,pairedLetter_odd,wordP,wordQ,pairedLetter_even]
      rfl
    obtain ⟨_,_,hr,hs⟩ := (ht.2 i).1
    have h1 := half_val hη hb (openChoice (w i)) (by norm_num : (1:ℝ)^2=1) y hr.ne'
    have h2 := half_val hη hb Length827Bridge.full (by norm_num : (-1:ℝ)^2=1)
      (half η ζ b (openChoice (w i)) 1 y) hs.ne'
    refine ⟨c*radius η ζ b (openChoice (w i)) 1 y *
      radius η ζ b Length827Bridge.full (-1) (half η ζ b (openChoice (w i)) 1 y),
      mul_pos (mul_pos hc hr) hs,?_⟩
    rw [hStep,show walk η ζ b w (z 0).2.2 (2*i.val)=c • actualCoord b 1 y from hI]
    simp only [step_smul,h1,h2,smul_smul,mul_assoc,hF,next,neg_neg]

#print axioms half_val
#print axioms trail_walk
end MAIS.CoinLine.ParityChart.B5
