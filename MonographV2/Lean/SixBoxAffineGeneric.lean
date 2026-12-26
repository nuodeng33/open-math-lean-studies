import SixTau00JointRoot
import SixTau00Required
import DyadicMatrix
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- Original box affine data only. The sign/scale and interval parameters
are checked separately, and every concrete mode supplies its own values. -/
structure SixBoxAffine where
  centers : Array (ℤ × ℤ)
  rows : Array (Array (ℤ × ℤ))
  radius : Array (ℤ × ℤ)
  B : Array (Array ℤ)
  C : Array (Array ℤ)
  den : ℤ

def SixBoxAffine.cQ (d : SixBoxAffine) (i : ℕ) : ℚ :=
  sixTau00PairRat (d.centers.getD i (0,1))
def SixBoxAffine.aQ (d : SixBoxAffine) (i j : ℕ) : ℚ :=
  sixTau00PairRat ((d.rows.getD i #[]).getD j (0,1))
def SixBoxAffine.rQ (d : SixBoxAffine) (i : Fin 12) : ℚ :=
  sixTau00PairRat (d.radius.getD i.val (0,1))
def SixBoxAffine.Bint (d : SixBoxAffine) : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => (d.B.getD i.val #[]).getD j.val 0
def SixBoxAffine.Cint (d : SixBoxAffine) : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => (d.C.getD i.val #[]).getD j.val 0
def SixBoxAffine.Breal (d : SixBoxAffine) : Matrix (Fin 12) (Fin 12) ℝ :=
  ((d.den:ℝ)⁻¹) • d.Bint.map (fun x:ℤ => (x:ℝ))
def SixBoxAffine.input (d : SixBoxAffine) (v : Fin 38→ℝ) (i : ℕ) : ℝ :=
  (d.cQ i:ℝ) + ∑ j:Fin 38, (d.aQ i j.val:ℝ) * v j
def SixBoxAffine.widthQ (d : SixBoxAffine) (i : ℕ) : ℚ :=
  ∑ j:Fin 38, |d.aQ i j.val|

theorem SixBoxAffine.Breal_injective (d : SixBoxAffine) (hden : d.den≠0)
    (hw : ∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0) :
    Function.Injective d.Breal.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (dyadicMatrix_det_ne_zero _ _ _ hden hw)

theorem SixBoxAffine.input_continuous (d : SixBoxAffine) (i : ℕ) :
    Continuous (fun v => d.input v i) :=
  pure_affine_continuous (fun j:Fin 38 => (d.aQ i j.val:ℝ)) (d.cQ i:ℝ)

theorem SixBoxAffine.input_guard (d : SixBoxAffine) (i : ℕ) (lo hi : ℚ)
    (hlo : lo < d.cQ i-d.widthQ i) (hhi : d.cQ i+d.widthQ i < hi)
    (v : Fin 38→ℝ) (hv : ∀ j, |v j|≤1) :
    (lo:ℝ)<d.input v i ∧ d.input v i<(hi:ℝ) := by
  have hz := abs_sum_unit_bound (fun j:Fin 38 => (d.aQ i j.val:ℝ)) v hv
  have hw : (d.widthQ i:ℝ)=(∑ j:Fin 38, |(d.aQ i j.val:ℝ)|) := by
    simp [SixBoxAffine.widthQ]
  rw [←hw] at hz
  have h1 := (Rat.cast_lt (K:=ℝ)).2 hlo
  have h2 := (Rat.cast_lt (K:=ℝ)).2 hhi
  push_cast at h1 h2
  have hz' := abs_le.mp hz
  unfold SixBoxAffine.input
  constructor <;> linarith [hz'.1,hz'.2]

def SixBoxAffine.extCenter (d : SixBoxAffine) (j : Fin 26) : ℝ :=
  (d.cQ (12+j.val):ℝ)
def SixBoxAffine.extRadius (d : SixBoxAffine) (j : Fin 26) : ℝ :=
  (d.aQ (12+j.val) j.val:ℝ)

theorem SixBoxAffine.external_identity (d : SixBoxAffine)
    (hshape : ∀ j:Fin 26, ∀ k:Fin 38, k.val≠j.val → d.aQ (12+j.val) k.val=0)
    (v : Fin 38→ℝ) (j : Fin 26) :
    d.input v (12+j.val)=d.extCenter j+d.extRadius j*v ⟨j.val,by omega⟩ := by
  unfold SixBoxAffine.input SixBoxAffine.extCenter SixBoxAffine.extRadius
  rw [Finset.sum_eq_single ⟨j.val,by omega⟩]
  · intro k _ hk
    rw [hshape j k (fun h => hk (Fin.ext h)),Rat.cast_zero,zero_mul]
  · simp

def SixBoxAffine.req (d : SixBoxAffine) (raw : (Fin 38→ℝ)→Fin 26→ℝ)
    (v : Fin 38→ℝ) (j : Fin 26) : ℝ :=
  (raw v j-d.extCenter j)/d.extRadius j

theorem SixBoxAffine.req_continuous (d : SixBoxAffine)
    (raw : (Fin 38→ℝ)→Fin 26→ℝ) (hr : ∀ j, Continuous (fun v=>raw v j)) :
    Continuous (d.req raw) := by
  apply continuous_pi
  intro j
  exact ((hr j).sub continuous_const).div_const _

theorem SixBoxAffine.req_bound (d : SixBoxAffine)
    (raw : (Fin 38→ℝ)→Fin 26→ℝ)
    (hrpos : ∀ j, 0<d.extRadius j)
    (hr : ∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ j,|raw v j-d.extCenter j|≤d.extRadius j)
    (v : Fin 38→ℝ) (hv : ∀ j,|v j|≤1) (j : Fin 26) :
    |d.req raw v j|≤1 := by
  unfold SixBoxAffine.req
  rw [abs_div,abs_of_pos (hrpos j)]
  exact (div_le_one (hrpos j)).mpr (hr v hv j)

theorem SixBoxAffine.exterior_at_joint (d : SixBoxAffine)
    (hshape : ∀ j:Fin 26, ∀ k:Fin 38, k.val≠j.val → d.aQ (12+j.val) k.val=0)
    (hrpos : ∀ j,0<d.extRadius j)
    (raw : (Fin 38→ℝ)→Fin 26→ℝ) (v : Fin 38→ℝ)
    (he : leftPart (m:=26) (n:=12) v=d.req raw v) (j : Fin 26) :
    d.input v (12+j.val)=raw v j := by
  have h := congrFun he j
  change v ⟨j.val,by omega⟩=(raw v j-d.extCenter j)/d.extRadius j at h
  rw [d.external_identity hshape,h]
  (field_simp [(hrpos j).ne']; ring)

/-- All three genuine original graph families share the fixed-point step.
The exact residual row inequalities are still independently required. -/
theorem SixBoxAffine.joint_root (d : SixBoxAffine)
    (g : Array GraphOp) (ends : Fin 12→ℕ)
    (hden : d.den≠0)
    (hw : ∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0)
    (hrad : ∀ i:Fin 12,0<(d.rQ i:ℝ))
    (req : (Fin 38→ℝ)→Fin 26→ℝ) (hc : Continuous req)
    (hb : ∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ j,|req v j|≤1)
    (hrows : ∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(d.Breal.mulVec (fun j=>evalGraphReal g (d.input v) (ends j))) i-
          (d.rQ i:ℝ)*rightPart (m:=26) (n:=12) v i|<(d.rQ i:ℝ)) :
    ∃ v:Fin 38→ℝ,(∀ j,|v j|≤1)∧leftPart (m:=26) (n:=12) v=req v∧
      ∀ i:Fin 12,evalGraphReal g (d.input v) (ends i)=0 := by
  let F := fun (v:Fin 38→ℝ) (i:Fin 12) => evalGraphReal g (d.input v) (ends i)
  have hf (i:Fin 12):Continuous (fun v=>F v i) :=
    evalGraphReal_continuous g d.input d.input_continuous (ends i)
  obtain ⟨v,hv,he,hz⟩ := normalized_joint_residual_root (m:=26) (n:=12)
    d.Breal (d.Breal_injective hden hw) (fun i=>(d.rQ i:ℝ)) hrad F req hf hc hb hrows
  exact ⟨v,hv,he,fun i=>congrFun hz i⟩

#print axioms SixBoxAffine.input_guard
#print axioms SixBoxAffine.external_identity
#print axioms SixBoxAffine.exterior_at_joint
#print axioms SixBoxAffine.joint_root
end
end ChapterSixVolume
