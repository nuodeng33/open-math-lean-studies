import BRowOriginalInverse
open Polynomial
namespace MultiplicationBudget.BRowBridge
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

omit [Nontrivial R] [Algebra ℚ R] in
lemma original_pack (z:AffineB.Labels R) :
    pack (AffineB.octic z) (AffineB.twelfth z) (z 5) (AffineB.adj z) (AffineB.term z) (z 10)
      (AffineB.residual z)=z := by
  funext i
  fin_cases i
  all_goals simp [pack,AffineB.octic,AffineB.twelfth,AffineB.adj,AffineB.term,AffineB.residual,
    OrderedB.lin4,OrderedB.lin2,coeff_C_mul,coeff_X_pow]

theorem original_factors (z:AffineB.Labels R) :
    secC (AffineB.F z) (origInput z)=AffineB.octic z ∧
    secD (AffineB.F z) (origInput z)=AffineB.twelfth z := by
  let Y:=AffineB.F z
  let w:=origInput z
  let T:=originalT z
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  let V:=origV z
  let W:=origW z
  obtain ⟨hT,hV,hW⟩:=originalT_agree z
  change sectionT Y w=T at hT
  change vOf Y T=V+C (2*w.t) at hV
  change wOf Y T=W at hW
  have hc : w.u=V.coeff 0+2*w.t-C8.coeff 0 := rfl
  have hx : w.x=z 5 := rfl
  have hbar : wbar (V+C (2*w.t)) W=wbar V W := by unfold wbar;simp
  have hcorr := (orig_corr (z:=z)).1
  change V=C8+lowCorr V W (z 5) (V.coeff 0-C8.coeff 0) at hcorr
  have hCeq : secC Y w=C8 := by
    unfold secC secV secW
    rw [hT,hV,hW,hc,hx,cFactor,lowCorr,hbar]
    have he : V-C8=C (z 5)*wbar V W+C (V.coeff 0-C8.coeff 0) := by
      change V-C8=lowCorr V W (z 5) (V.coeff 0-C8.coeff 0)
      linear_combination hcorr
    simp only [map_add,map_sub,map_mul,map_ofNat] at he ⊢
    linear_combination he
  have hDeq : secD Y w=D := by
    unfold secD secW
    rw [hT,hW]
    unfold T originalT dFactor small
    change D-C w.t*W-small w.c w.s w.r+C w.t*W+C w.s*X^2+C w.r*X+C w.c=D
    unfold small
    ring
  exact ⟨hCeq,hDeq⟩

theorem original_remaining (z:AffineB.Labels R) :
    secU (AffineB.F z) (origInput z)=AffineB.adj z ∧
    secS (AffineB.F z) (origInput z)=AffineB.term z ∧
    secBeta (AffineB.F z) (origInput z)=z 10 ∧
    secRsub (AffineB.F z) (origInput z)=AffineB.residual z := by
  let Y:=AffineB.F z
  let w:=origInput z
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  have hc:=AffineB.octic_top z
  obtain ⟨hc',hd'⟩:=original_factors z
  change secC Y w=C8 at hc'
  change secD Y w=D at hd'
  have hx : w.x=z 5 := rfl
  have hQ : secQuot Y w=C8*(D+C (z 5)*C8+AffineB.adj z)+AffineB.term z := by
    unfold secQuot;rw [hd'];exact orig_quot
  have hR : secR Y w=C (z 10)*C8+AffineB.residual z := by
    unfold secR;rw [hd'];exact orig_rem
  have hrem := (orig_term_low z).1
  have hdiv := div_modByMonic_unique (D+C (z 5)*C8+AffineB.adj z) (AffineB.term z)
    hc.monic (f:=secQuot Y w) ⟨by rw [hQ];ring,degree_lt_of_bound hrem hc.monic hc.degree (by decide)⟩
  have hLast : secLast Y w=D+C (z 5)*C8+AffineB.adj z := by unfold secLast;rw [hc'];exact hdiv.1
  have hS : secS Y w=AffineB.term z := by unfold secS;rw [hc'];exact hdiv.2
  have hU : secU Y w=AffineB.adj z := by rw [secU,hLast,hd',hc',hx];ring
  have hB : secBeta Y w=z 10 := by
    rw [secBeta,hR,coeff_add,coeff_C_mul,hc.top,
      coeff_eq_zero_above (orig_res_low z).1 (by decide),mul_one,add_zero]
  have hR' : secRsub Y w=AffineB.residual z := by rw [secRsub,hR,hB,hc'];ring
  exact ⟨hU,hS,hB,hR'⟩

/-- Original 31→11→31 is the identity, on arbitrary rational algebras,
without inverting h, x, or any geometric coordinate. -/
theorem recover_extract (z:AffineB.Labels R) :
    recover (AffineB.F z) (origInput z)=z := by
  obtain ⟨hC,hD⟩:=original_factors z
  obtain ⟨hU,hS,hB,hR⟩:=original_remaining z
  have hLs:=orig_term_low z
  have hLr:=orig_res_low z
  have eS : spillS (AffineB.term z)=0 := by
    unfold spillS
    rw [coeff_eq_zero_above hLs.1 (by decide : 4<7),coeff_eq_zero_above hLs.1 (by decide : 4<6),
      coeff_eq_zero_above hLs.1 (by decide : 4<5),hLs.2];simp
  have eR : spillR (AffineB.residual z)=0 := by
    unfold spillR
    rw [coeff_eq_zero_above hLr.1 (by decide : 4<11),coeff_eq_zero_above hLr.1 (by decide : 4<10),
      coeff_eq_zero_above hLr.1 (by decide : 4<9),coeff_eq_zero_above hLr.1 (by decide : 4<7),
      coeff_eq_zero_above hLr.1 (by decide : 4<6),coeff_eq_zero_above hLr.1 (by decide : 4<5),hLr.2];simp
  unfold recover secTerm secLow
  rw [hC,hD,hU,hS,hB,hR,eS,eR,sub_zero,sub_zero]
  exact original_pack z

theorem original_rows (z:AffineB.Labels R) : rows (AffineB.F z) (origInput z)=0 :=
  (rows_zero_iff (AffineB.F_top z) (origInput z)).2 (by rw [recover_extract])

lemma source_to_rows (y z : AffineB.Labels R) (h : AffineB.F z=NormalB.target y) :
    rows (NormalB.target y) (extract (NormalB.target y) z)=0 := by
  rw [←h]
  exact original_rows z

lemma source_inverse (y z : AffineB.Labels R) (h : AffineB.F z=NormalB.target y) :
    recover (NormalB.target y) (extract (NormalB.target y) z)=z := by
  rw [←h]
  exact recover_extract z

lemma rows_to_source (y : AffineB.Labels R) (w:RowInput R) (h:rows (NormalB.target y) w=0) :
    AffineB.F (recover (NormalB.target y) w)=NormalB.target y :=
  (rows_zero_iff (NormalB.target_top y) w).1 h

lemma rows_inverse (y : AffineB.Labels R) (w:RowInput R) (h:rows (NormalB.target y) w=0) :
    extract (NormalB.target y) (recover (NormalB.target y) w)=w := by
  have hh:=rows_to_source y w h
  have H:=extract_recover (NormalB.target_top y) w
  rw [hh] at H
  exact H

/-- Solution schemes represented functorially: for every nontrivial
commutative rational algebra, their A-valued points are mutually inverse,
including nilpotent-valued solutions. No localization on the 11-row side. -/
def solutionEquiv (y:AffineB.Labels R) :
    {z:AffineB.Labels R // AffineB.F z=NormalB.target y} ≃
    {w:RowInput R // rows (NormalB.target y) w=0} where
  toFun z:=⟨extract (NormalB.target y) z.val,source_to_rows y z.val z.property⟩
  invFun w:=⟨recover (NormalB.target y) w.val,rows_to_source y w.val w.property⟩
  left_inv z:=Subtype.ext (source_inverse y z.val z.property)
  right_inv w:=Subtype.ext (rows_inverse y w.val w.property)

#print axioms recover_extract
#print axioms original_rows
#print axioms solutionEquiv
end
end MultiplicationBudget.BRowBridge
