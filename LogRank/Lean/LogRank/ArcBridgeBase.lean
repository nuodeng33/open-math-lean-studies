module

public import LogRank.ArcReadMixed
public import LogRank.ArcMarkPatch
public import LogRank.ArcGateLinear

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ}

def bridgeMix (G : Op Z d) : Bi Z d := G * Arc.link Z d * kronecker G G

def bridgeStep (G J : Op Z d) : Op Z d :=
  bent (bridgeMix G) * G - bent (bridgeMix J) * G


theorem forked_zero_lt_two (w : Key Z d) (hw : w.val.length < 2) (p : Duo Z d) :
    forked Z d w p = 0 := by
  rw [forked,Matrix.mul_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases hq : q.1.val.length + q.2.val.length = w.val.length
  · change _ * (stem Z d q.1 p.1 * stem Z d q.2 p.2) = _
    have hz (v : Key Z d) (hv : v.val.length = 0) (j : Key Z d) : stem Z d v j = 0 := by
      have he : v = empty Z d := Subtype.ext (List.length_eq_zero_iff.mp hv)
      rw [he,stem,diagonal_mul]
      simp [present]
    rcases (by omega : q.1.val.length = 0 ∨ q.2.val.length = 0) with ha | hb
    · rw [hz _ ha,zero_mul,mul_zero]
    rw [hz _ hb,mul_zero,mul_zero]
  rw [transpose_apply,cut_length _ _ _ hq,zero_mul]

theorem bridge_zero (G J : Op Z d) (i w : Key Z d) (hw : w.val.length < 2) :
    bridgeStep G J w i = 0 := by
  have he (B : Bi Z d) : (bent B * G) w i = (stem Z d * G) w i := by
    rw [bent,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.sub_apply]
    simp only [Matrix.smul_apply,Matrix.mul_apply,forked_zero_lt_two w hw,
      zero_mul,sum_const_zero,smul_zero,sub_zero]
  rw [bridgeStep,Matrix.sub_apply,he,he,sub_self]

variable {G J : Op Z d}

theorem bridge_identity (hG : Gᵀ = G) (gG : G*G = G) (hg : G*J = G) :
    bridgeStep G J = forked Z d *
      ((1/2:ℝ) • (G * Arc.link Z d * (kronecker J J - kronecker G G)))ᵀ := by
  have he (B : Bi Z d) : bent B * G = stem Z d * G -
      forked Z d * ((1/2:ℝ) • (G * B))ᵀ := by
    rw [bent,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,transpose_smul,
      transpose_mul,hG,Matrix.mul_smul]
  rw [bridgeStep,he,he,sub_sub_sub_cancel_left,← Matrix.mul_sub,
    ← transpose_sub,← smul_sub,bridgeMix,bridgeMix,← Matrix.mul_assoc G (J * _),
    ← Matrix.mul_assoc G J,hg,← Matrix.mul_assoc G (G * _),← Matrix.mul_assoc G G,gG,
    Matrix.mul_sub]

end LogRank.Square.Fast.Arc
