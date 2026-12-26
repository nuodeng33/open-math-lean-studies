import Dilation55
/-! Hitting two local quartic sections suffices for all large quartic readouts;
the degree-56 normalization and all individual dilation weights are preserved. -/
namespace MF25.ChapterSix.HistoryJets.Dilation55
open Polynomial Set MF25.ChapterSix.Quartic Metric MF25.ChapterSix.HistoryJets
noncomputable section
def row (i : Fin 51) := if i.val=50 then 3 else i.val+5
private theorem row_lt (i:Fin 51) : row i<56 := by unfold row; split <;> omega
private theorem at_row (p:Pol) (i:Fin 51) : projectBase p i=p.coeff (row i) := by
  change (if i.val=50 then p.coeff 3 else p.coeff (i.val+5))=_
  unfold row;split <;> rfl
theorem coeff_scaled {r:ℝ} (hr:0<r) (v:Params) {j:ℕ} (hj:j≤56) :
    (Tilt55.output (transform r v)).coeff j = r^(56-j)*(Tilt55.output v).coeff j := by
  apply mul_right_cancel₀ (pow_ne_zero j hr.ne') 
  rw [coeff_transform]
  have h : r^(56-j) * r^j = r^56 := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [←h]; ring
/-- Native seed hypothesis, not a generic-rank theorem: both signs of the
quartic at the exact zero higher target must admit a true neighborhood. -/
def TwoLocalQuartics : Prop := ∃ ε:ℝ, 0<ε ∧ ∀ y:Base, (∀ i, |y i|<ε) →
    ∀ σ:ℝ, |σ|=1 → ∃ v:Params, normalized (Tilt55.output v) ∧
    projectBase (Tilt55.output v)=y ∧ (Tilt55.output v).coeff 4=σ
theorem exterior55_of_two_local_quartics (hp:TwoLocalQuartics) (M:ℝ) :
    ∃ R:ℝ, 0≤R ∧ ∀ x:Base, (∀ i, |x i|≤M) → ∀ a:ℝ, R < |a| → pair x a∈rawTilted := by
  obtain ⟨ε,he,patch⟩:=hp
  let K:=max 1 (M/ε)
  have hK : 1≤K:=le_max_left _ _
  refine ⟨K^52,pow_nonneg (by linarith : 0≤K) _,?_⟩
  intro x hx a ha
  let r:=|a|^((52:ℝ)⁻¹)
  have ra:r^52=|a| := Real.rpow_inv_natCast_pow (abs_nonneg a) (by decide : (52:ℕ)≠0)
  have hr0:0≤r:=Real.rpow_nonneg (abs_nonneg _) _
  have hr:K<r := (pow_lt_pow_iff_left₀ (by linarith) hr0 (by decide : (52:ℕ)≠0)).mp (by rw [ra];exact ha)
  have hr1:1≤r:=hK.trans hr.le
  have hrp:0<r:=by linarith
  have hrad: M<r*ε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hr)
  let y:Base := WithLp.toLp 2 fun i:Fin 51=>x i/r^(56-row i)
  have hy (i:Fin 51):|y i|<ε := by
    change |x i / r^(56-row i)| < ε
    rw [abs_div,abs_of_pos (pow_pos hrp _),div_lt_iff₀ (pow_pos hrp _)]
    have e:= le_self_pow₀ hr1 (show 56-row i ≠ 0 by have := row_lt i;omega)
    exact (hx i).trans_lt (hrad.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right e he.le]))
  let σ := a/r^52
  have hσ : |σ|=1 := by
    dsimp [σ]; rw [abs_div,abs_of_pos (pow_pos hrp _),←ra,div_self (pow_ne_zero _ hrp.ne')]
  obtain ⟨v,hn,hb,hq⟩:= patch y hy σ hσ
  let V := transform r v
  have hN:normalized (Tilt55.output V) := by
    constructor
    · rw [coeff_scaled hrp _ (by decide : 56≤56),hn.1];norm_num
    · rw [coeff_scaled hrp _ (by decide : 55≤56),hn.2,mul_zero]
  refine ⟨.t55,V,hN,?_⟩
  change pair (projectBase (Tilt55.output V)) ((Tilt55.output V).coeff 4)=pair x a
  refine congrArg₂ pair ?_ ?_
  · apply PiLp.ext;intro i
    rw [at_row,coeff_scaled hrp _ (row_lt i).le,←at_row,hb]
    change r^(56-row i)*(x i/r^(56-row i))=x i
    field_simp [hrp.ne']
  · rw [coeff_scaled hrp _ (by decide : 4≤56),hq]
    change r^52*(a/r^52)=a
    field_simp [hrp.ne']
theorem common_maximum_of_two_local_quartics (hp:TwoLocalQuartics) (M:ℝ) :
    ∃ R:ℝ, 0≤R ∧ ∀ x:Base, (∀ i, |x i|≤M) → ∃ a∈Icc (-R) R,
      infDist (pair x a) (closure rawTilted)=eL56 x := by
  obtain ⟨R,hR,H⟩:=exterior55_of_two_local_quartics hp M
  exact ⟨R,hR,eL56_attained_of_exterior (S:={x:Base | ∀ i, |x i|≤M}) hR
    (fun x hx a ha=>subset_closure (H x hx a ha))⟩
#print axioms exterior55_of_two_local_quartics
#print axioms common_maximum_of_two_local_quartics
end
end MF25.ChapterSix.HistoryJets.Dilation55
