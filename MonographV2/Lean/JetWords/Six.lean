import JetWords.Forms
import SixBoxAffineGeneric
namespace JetWords.Six
open ChapterSixVolume
noncomputable section
set_option maxHeartbeats 900000

def table (a : SixBoxAffine) : Test :=
  ⟨12,26,a.B,a.den,a.radius,false⟩

def rawCenter (a : SixBoxAffine) (i : ℕ) := a.centers.getD i (0,1)
def rawEntry (a : SixBoxAffine) (i j : ℕ) := (a.rows.getD i #[]).getD j (0,1)

def Calibrated (k : ℕ) (a : SixBoxAffine) (xs : Array Input) : Prop :=
  (∀ i : Fin 38, Match ⟨38,k⟩ (xs.getD i.val default) (rawCenter a i.val) (rawEntry a i.val)) ∧
  (∀ i : Fin 12, (table a).r i.val = a.radius.getD i.val (0,1))

instance (k : ℕ) (a : SixBoxAffine) (xs : Array Input) :
    Decidable (Calibrated k a xs) := by unfold Calibrated; infer_instance

theorem pair_cast (z : ℤ × ℤ) : (sixTau00PairRat z : ℝ) = ratio z := by
  simp [sixTau00PairRat,ratio]

theorem inputs (a : SixBoxAffine) (k : ℕ) (v : Fin 38 → ℝ) (j : Fin 38) :
    a.input v j.val = expected (m:=⟨38,k⟩) v (rawCenter a j.val) (rawEntry a j.val) := by
  simp only [SixBoxAffine.input,SixBoxAffine.cQ,SixBoxAffine.aQ,pair_cast]
  rfl

def Rows (a : SixBoxAffine) (ops : Array GraphOp) (ends : Array ℕ) : Prop :=
  ∀ v : Fin 38 → ℝ, (∀ i, |v i| ≤ 1) → ∀ j : Fin 12,
    |(a.Breal.mulVec (fun l => evalGraphReal ops (a.input v) ends[l.val]!)) j -
      (a.rQ j:ℝ)*rightPart (m:=26) (n:=12) v j| < (a.rQ j:ℝ)

theorem row_proof {k : ℕ} {xs : Array Input} {ops : Array GraphOp} {ends : Array ℕ}
    {a : SixBoxAffine} (hc : Calibrated k a xs)
    (hg : GraphTopological ops) (hn : fits 38 ops = true) (he : ends.size = 12)
    (hp : accepts ⟨38,k⟩ xs ops ends (table a) = true) : Rows a ops ends := by
  intro v hv i
  have h := from_forms hp hn (rawCenter a) (rawEntry a) hc.1
    (v:=v) hv (evalGraphReal_realizes ops (a.input v) hg) (inputs a k v)
  obtain ⟨hi,-,r⟩ := h.1 i
  have hr : (table a).radiusReal i.val = (a.rQ i:ℝ) := by
    rw [Test.radiusReal,hc.2,SixBoxAffine.rQ,pair_cast]
    rfl
  have heq (j : Fin 12) : ends.getD j.val 0 = ends[j.val]! := by
    have hj : j.val < ends.size := by rw [he];exact j.isLt
    simp [Array.getD,hj]
  rw [hr] at r
  rw [abs_sub_comm]
  change |(a.rQ i:ℝ) * v (Fin.natAdd 26 i) - ∑ j : Fin 12,
    (table a).inverseReal i.val j.val * evalGraphReal ops (a.input v) (ends.getD j.val 0)| <
      (a.rQ i:ℝ) at r
  simp_rw [heq] at r
  simp only [Test.inverseReal,Test.weight,table,div_eq_inv_mul] at r
  simpa only [rightPart, Matrix.mulVec, dotProduct, SixBoxAffine.Breal,SixBoxAffine.Bint,Matrix.smul_apply,
    Matrix.map_apply,smul_eq_mul] using r

#print axioms row_proof
end
end JetWords.Six
