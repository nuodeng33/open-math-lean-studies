import SixConeRequired
import SixTau00InputSound
import SixTau00JointRoot
namespace ChapterSixVolume
noncomputable section
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

/-- Actual original cone affine predictor, after the checked original
input permutation into the same 720-node graph. -/
def sixCone00InputModel (i:Fin 38):TaylorModel (Fin 38) (Fin sixTauK):=
  ⟨sixTau00PairReal (sixCone00Centers.getD i.val (0,1)),
    fun j=>sixTau00PairReal ((sixCone00Rows.getD i.val #[]).getD j.val (0,1)),
    fun _ _=>0,fun _=>0⟩

def sixCone00InputReal (v:Fin 38→ℝ) (i:ℕ):ℝ:=
  if h:i<38 then (sixCone00InputModel ⟨i,h⟩).c+
    (sixCone00InputModel ⟨i,h⟩).linear v else 0

theorem sixCone00InputDenoms :
    (∀ i:Fin 38,0<(sixCone00Centers.getD i.val (0,1)).2) ∧
    (∀ i j:Fin 38,0<((sixCone00Rows.getD i.val #[]).getD j.val (0,1)).2):=by decide +kernel

theorem sixCone00S_pos:0<sixCone00S:=by decide +kernel

attribute [local irreducible] sixCone00Centers sixCone00Rows sixCone00Eps

theorem sixCone00Input_sound (i:Fin 38):
    ((sixCone00Input i).thaw 38 sixTauK).Sound sixCone00S (sixCone00InputModel i):=
  affineFrozenInput_sound sixCone00S (sixCone00Centers.getD i.val (0,1))
    (fun j=>((sixCone00Rows.getD i.val #[]).getD j.val (0,1)))
    (sixCone00InputDenoms.1 i) (sixCone00InputDenoms.2 i)

theorem sixCone00Input_continuous (i:ℕ):
    Continuous (fun v:Fin 38→ℝ=>sixCone00InputReal v i):=by
  by_cases hi:i<38
  · simp only [sixCone00InputReal,dite_eq_left hi]
    let m:=sixCone00InputModel ⟨i,hi⟩
    have hc:=pure_affine_continuous m.a m.c
    simpa only [TaylorModel.linear,m] using hc
  · simp only [sixCone00InputReal,dite_eq_right hi]
    exact continuous_const

/-- Actual xi lower and upper guards, from the existing exact integer
certificate; no numerical point approximation. -/
theorem sixCone00_xi_guard (v:Fin 38→ℝ) (hv:∀ k,|v k|≤1):
    (1/500:ℝ)<sixCone00InputReal v 12 ∧ sixCone00InputReal v 12<(315/10000:ℝ)/9:=by
  let D:=sixCone00XiJet
  let m:=sixCone00InputModel (12:Fin 38)
  have hm:D.Sound sixCone00S m:=sixCone00Input_sound _
  have hs:0<(sixCone00S:ℝ):=by exact_mod_cast sixCone00S_pos
  have hl:((D.c.lo:ℤ):ℝ)/sixCone00S≤m.c:=(div_le_iff₀ hs).mpr (by simpa [mul_comm] using hm.1.1)
  have hh:m.c≤((D.c.hi:ℤ):ℝ)/sixCone00S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using hm.1.2)
  have ha:=DyadicJet.normA_sound sixCone00S_pos hm
  have hab:=m.abs_linear v hv
  have hinput:sixCone00InputReal v 12=m.c+m.linear v:=rfl
  have h1:(1/500:ℝ)<((D.c.lo:ℝ)-(D.normA:ℝ))/sixCone00S:=by
    apply (lt_div_iff₀ hs).2
    have hq:(sixCone00S:ℝ)<500*((D.c.lo:ℝ)-(D.normA:ℝ)):=by
      exact_mod_cast sixCone00_xi_guard_check.1
    linarith
  have h2:((D.c.hi:ℝ)+(D.normA:ℝ))/sixCone00S < (315/10000:ℝ)/9:=by
    apply (div_lt_iff₀ hs).2
    have hq:90000*((D.c.hi:ℝ)+(D.normA:ℝ))<315*(sixCone00S:ℝ):=by
      exact_mod_cast sixCone00_xi_guard_check.2
    linarith
  rw [hinput]
  rw [sub_div] at h1
  rw [add_div] at h2
  exact ⟨by linarith [neg_abs_le (m.linear v)],by linarith [le_abs_self (m.linear v)]⟩

def sixCone00EpsReal (j:Fin 26):ℝ:=sixTau00PairReal (sixCone00Eps.getD j.val (0,1))

theorem sixCone00_eps_real (j:Fin 26):
    sixCone00EpsReal j=(315/10000:ℝ)^(sixConeWeights.getD j.val 0):=by
  let e:=sixCone00Eps.getD j.val (0,1)
  let k:=sixConeWeights.getD j.val 0
  have h:=sixCone00_eps_exact j
  change 0<e.2 ∧ e.1*(10000:ℤ)^k=e.2*(315:ℤ)^k at h
  change (e.1:ℝ)/e.2=(315/10000:ℝ)^k
  rw [div_pow]
  apply (div_eq_div_iff (by exact_mod_cast h.1.ne') (pow_ne_zero _ (by norm_num))).mpr
  rw [mul_comm ((315:ℝ)^k) (e.2:ℝ)]
  exact_mod_cast h.2

theorem sixCone00_eps_pos (j:Fin 26):0<sixCone00EpsReal j:=by
  rw [sixCone00_eps_real]
  positivity

/-- Exact external affine input rows in the original order, using the
already certified cone input permutation rather than a new chart. -/
theorem sixCone00_external_identity (v:Fin 38→ℝ) (j:Fin 26):
    sixCone00InputReal v (sixConeExternalIndex j).val=
      sixCone00EpsReal j*v ⟨j.val,by omega⟩:=by
  unfold sixCone00InputReal
  rw [dite_eq_left (sixConeExternalIndex j).isLt]
  unfold sixCone00InputModel TaylorModel.linear sixCone00EpsReal
  rw [sixCone00_external_shape.1 j]
  change sixTau00PairReal (0,1)+(∑ k:Fin 38,
    sixTau00PairReal ((sixCone00Rows.getD (sixConeExternalIndex j).val #[]).getD k.val (0,1))*v k)=_
  rw [Finset.sum_eq_single ⟨j.val,by omega⟩]
  · rw [sixCone00_external_shape.2.1 j]
    simp [sixTau00PairReal]
  · intro k _ hk
    have hne:k.val≠j.val:=fun h=>hk (Fin.ext h)
    rw [sixCone00_external_shape.2.2 j k hne]
    simp [sixTau00PairReal]
  · simp

def sixCone00ReqNormalized (ell:Fin 26→ℝ) (Ω:ℝ) (v:Fin 38→ℝ) (j:Fin 26):ℝ:=
  sixConeReq ell Ω (sixCone00InputReal v 12) j/sixCone00EpsReal j

theorem sixCone00_req_continuous (ell:Fin 26→ℝ) (Ω:ℝ):
    Continuous (sixCone00ReqNormalized ell Ω):=by
  apply continuous_pi
  intro j
  unfold sixCone00ReqNormalized sixConeReq
  exact (continuous_const.mul (((sixCone00Input_continuous 12).div_const Ω).pow _)).div_const _

theorem sixCone00_req_bound (ell:Fin 26→ℝ) (Ω:ℝ) (hΩ:Ω≠0)
    (hrow:∀ j,|ell j|≤(9*|Ω|)^(sixConeWeights.getD j.val 0))
    (v:Fin 38→ℝ) (hv:∀ k,|v k|≤1):
    ∀ j,|sixCone00ReqNormalized ell Ω v j|≤1:=by
  intro j
  have h:=sixCone00_xi_guard v hv
  have hb:=sixCone_required_all ell Ω (sixCone00InputReal v 12) hΩ
    (by linarith [h.1]) h.2 hrow j
  unfold sixCone00ReqNormalized
  rw [abs_div,abs_of_pos (sixCone00_eps_pos j)]
  apply (div_le_iff₀ (sixCone00_eps_pos j)).2
  rw [one_mul,sixCone00_eps_real]
  exact hb

theorem sixCone00_ext_at_joint (ell:Fin 26→ℝ) (Ω:ℝ) (v:Fin 38→ℝ)
    (he:leftPart (m:=26) (n:=12) v=sixCone00ReqNormalized ell Ω v) (j:Fin 26):
    sixCone00InputReal v (sixConeExternalIndex j).val=
      sixConeReq ell Ω (sixCone00InputReal v 12) j:=by
  have hh:=congrFun he j
  change v ⟨j.val,by omega⟩=sixCone00ReqNormalized ell Ω v j at hh
  rw [sixCone00_external_identity,hh]
  unfold sixCone00ReqNormalized
  field_simp [(sixCone00_eps_pos j).ne']

#print axioms sixCone00_xi_guard
#print axioms sixCone00_external_identity
#print axioms sixCone00_req_bound
#print axioms sixCone00_ext_at_joint
end
end ChapterSixVolume
