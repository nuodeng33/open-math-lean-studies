import SixTau00GuardExt
import SixConeConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sixTau00Tscale (v:Fin 38→ℝ):ℝ:= -(-sixTau00InputReal v 11)^(1/3:ℝ)
def sixTau00T0 : ℝ:=3220719/10^9
def sixTau00T1 : ℝ:=3565014/10^9

theorem sixTau00_scale_guard (v:Fin 38→ℝ) (hv:∀ j,|v j|≤1):
    sixTau00Tscale v<0 ∧ (sixTau00Tscale v)^3=sixTau00InputReal v 11 ∧
    sixTau00T0 < |sixTau00Tscale v| ∧ |sixTau00Tscale v| < sixTau00T1:=by
  obtain ⟨hl,hh⟩:=sixTau00_tau_guard v hv
  have hneg:0< -sixTau00InputReal v 11:=by linarith [show (0:ℝ)<((3220719:ℝ)/10^9)^3 by positivity]
  let A:=(-sixTau00InputReal v 11)^(1/3:ℝ)
  have hA:0<A:=Real.rpow_pos_of_pos hneg _
  have hp:A^3= -sixTau00InputReal v 11:=by
    dsimp [A]
    rw [←Real.rpow_mul_natCast hneg.le]
    norm_num
  have hT:sixTau00Tscale v= -A:=rfl
  have h1:0<sixTau00T1:=by norm_num [sixTau00T1]
  have hAlo:sixTau00T0<A:=by
    by_contra! h
    have hp':A^3≤sixTau00T0^3:=pow_le_pow_left₀ hA.le h _
    unfold sixTau00T0 at hp'
    linarith
  have hAhi:A<sixTau00T1:=by
    by_contra! h
    have hp':sixTau00T1^3≤A^3:=pow_le_pow_left₀ h1.le h _
    unfold sixTau00T1 at hp'
    linarith
  rw [hT,abs_neg,abs_of_pos hA]
  refine ⟨neg_neg_of_pos hA,?_,hAlo,hAhi⟩
  rw [show (-A)^3= -(A^3) by ring,hp,neg_neg]

theorem sixTau00_scale_continuous : Continuous sixTau00Tscale:=by
  have hi:Continuous (fun v:Fin 38→ℝ=>sixTau00InputReal v 11):=by
    unfold sixTau00InputReal
    simp only [dite_eq_left (by decide:11<38)]
    change Continuous (fun v:Fin 38→ℝ=>(sixTau00InputModel (11:Fin 38)).c+
      ∑ j:Fin 38,(sixTau00InputModel (11:Fin 38)).a j*v j)
    exact continuous_const.add (continuous_finsetSum Finset.univ fun j _=>
      continuous_const.mul (continuous_apply j))
  exact ((Real.continuous_rpow_const (q:=1/3) (by norm_num)).comp hi.neg).neg

def sixTau00ExtWeight (i:Fin 26):ℕ:=
  if i.val=0 then 1 else if i.val=25 then 4 else sixShiftWeight sixShiftRows[i.val-1]!

def sixTau00ExtBoundQ (i:Fin 26):ℚ:=
  if i.val=0 then 19/3 else if i.val=25 then 17/20 else sixShiftBound sixShiftRows[i.val-1]! 3249

def sixTau00PairRat (p:ℤ×ℤ):ℚ:=(p.1:ℚ)/p.2
def sixTau00CenterQ (i:Fin 26):ℚ:=sixTau00PairRat (sixTau00Centers.getD (12+i.val) (0,1))
def sixTau00RadiusQ (i:Fin 26):ℚ:=sixTau00PairRat ((sixTau00Rows.getD (12+i.val) #[]).getD i.val (0,1))

theorem sixTau00_ext_comparisons :
    (∀ i:Fin 26,i.val≠3→sixTau00CenterQ i=0 ∧
       sixTau00RadiusQ i=sixTau00ExtBoundQ i*(3565014/10^9:ℚ)^sixTau00ExtWeight i) ∧
    sixTau00CenterQ 3-sixTau00RadiusQ 3≤(-3249:ℚ)*(3565014/10^9)^2 ∧
    (-1625:ℚ)*(3220719/10^9)^2≤sixTau00CenterQ 3+sixTau00RadiusQ 3 :=by
  decide +kernel

theorem sixTau00_center_cast (i:Fin 26):
    (sixTau00CenterQ i:ℝ)=sixTau00ExternalCenter i:=by
  simp [sixTau00CenterQ,sixTau00PairRat,sixTau00ExternalCenter,sixTau00PairReal]

theorem sixTau00_radius_cast (i:Fin 26):
    (sixTau00RadiusQ i:ℝ)=sixTau00ExternalRadius i:=by
  simp [sixTau00RadiusQ,sixTau00PairRat,sixTau00ExternalRadius,sixTau00PairReal]

/-- All original exterior rows other than the shifted q row have
their prescribed absolute bounds. The q row is the exact original first
central interval. ell[0]=Omega, ell[25]=-c; all others are shifted slots. -/
def sixTau00TargetAllowed (ell:Fin 26→ℝ):Prop:=
  (∀ i:Fin 26,i.val≠3→|ell i|≤(sixTau00ExtBoundQ i:ℝ)) ∧
  -3249≤ell 3 ∧ ell 3≤-1625

def sixTau00ReqRaw (ell:Fin 26→ℝ) (v:Fin 38→ℝ) (i:Fin 26):ℝ:=
  ell i*(sixTau00Tscale v)^sixTau00ExtWeight i

def sixTau00Req (ell:Fin 26→ℝ) (v:Fin 38→ℝ) (i:Fin 26):ℝ:=
  (sixTau00ReqRaw ell v i-sixTau00ExternalCenter i)/sixTau00ExternalRadius i

theorem sixTau00_req_continuous (ell:Fin 26→ℝ):Continuous (sixTau00Req ell):=by
  apply continuous_pi
  intro i
  unfold sixTau00Req sixTau00ReqRaw
  exact ((continuous_const.mul (sixTau00_scale_continuous.pow _)).sub continuous_const).div_const _

theorem sixTau00_req_bound (ell:Fin 26→ℝ) (h: sixTau00TargetAllowed ell)
    (v:Fin 38→ℝ) (hv:∀ j,|v j|≤1) (i:Fin 26):|sixTau00Req ell v i|≤1:=by
  have hg:=sixTau00_scale_guard v hv
  have hr:=sixTau00_external_radius_pos i
  unfold sixTau00Req
  rw [abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  rw [one_mul]
  by_cases hi:i.val=3
  · have he:i=3:=Fin.ext hi
    subst i
    have hq:(sixTau00ExtWeight (3:Fin 26))=2:=by decide +kernel
    unfold sixTau00ReqRaw
    rw [hq]
    have ht0:0<sixTau00T0:=by norm_num [sixTau00T0]
    have hL:sixTau00T0^2≤sixTau00Tscale v^2:=by
      rw [←sq_abs (sixTau00Tscale v)]
      exact pow_le_pow_left₀ ht0.le hg.2.2.1.le _
    have hU:sixTau00Tscale v^2≤sixTau00T1^2:=by
      rw [←sq_abs (sixTau00Tscale v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hg.2.2.2.le _
    have hc₁:(sixTau00ExternalCenter 3)-(sixTau00ExternalRadius 3)≤
        (-3249:ℝ)*sixTau00T1^2:=by
      rw [←sixTau00_center_cast,←sixTau00_radius_cast]
      unfold sixTau00T1
      have hh:((sixTau00CenterQ 3-sixTau00RadiusQ 3:ℚ):ℝ)≤
          (((-3249:ℚ)*(3565014/10^9)^2:ℚ):ℝ):=
        Rat.cast_le.mpr sixTau00_ext_comparisons.2.1
      push_cast at hh
      exact hh
    have hc₂:(-1625:ℝ)*sixTau00T0^2≤
        sixTau00ExternalCenter 3+sixTau00ExternalRadius 3:=by
      rw [←sixTau00_center_cast,←sixTau00_radius_cast]
      unfold sixTau00T0
      have hh:(((-1625:ℚ)*(3220719/10^9)^2:ℚ):ℝ)≤
          ((sixTau00CenterQ 3+sixTau00RadiusQ 3:ℚ):ℝ):=
        Rat.cast_le.mpr sixTau00_ext_comparisons.2.2
      push_cast at hh
      exact hh
    have hlo:(-3249:ℝ)*sixTau00T1^2≤ell 3*sixTau00Tscale v^2:=by
      exact (mul_le_mul_of_nonpos_left hU (by norm_num)).trans
        (mul_le_mul_of_nonneg_right h.2.1 (sq_nonneg _))
    have hhi:ell 3*sixTau00Tscale v^2≤(-1625:ℝ)*sixTau00T0^2:=by
      exact (mul_le_mul_of_nonneg_right h.2.2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonpos_left hL (by norm_num))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hc:sixTau00ExternalCenter i=0:=by
      rw [←sixTau00_center_cast,sixTau00_ext_comparisons.1 i hi |>.1]
      norm_num
    have hrad:sixTau00ExternalRadius i=(sixTau00ExtBoundQ i:ℝ)*sixTau00T1^sixTau00ExtWeight i:=by
      rw [←sixTau00_radius_cast]
      unfold sixTau00T1
      have hh:=congrArg (fun q:ℚ=>(q:ℝ)) (sixTau00_ext_comparisons.1 i hi).2
      push_cast at hh
      exact hh
    rw [hc,sub_zero,hrad]
    unfold sixTau00ReqRaw
    rw [abs_mul,abs_pow]
    have hB:0≤(sixTau00ExtBoundQ i:ℝ):=(abs_nonneg _).trans (h.1 i hi)
    exact mul_le_mul (h.1 i hi) (pow_le_pow_left₀ (abs_nonneg _) hg.2.2.2.le _) (pow_nonneg (abs_nonneg _) _) hB

#print axioms sixTau00_scale_guard
#print axioms sixTau00_ext_comparisons
#print axioms sixTau00_req_bound
end
end ChapterSixVolume
