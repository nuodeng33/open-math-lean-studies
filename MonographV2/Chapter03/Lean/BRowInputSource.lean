import BRowPack
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000

omit [Nontrivial R] [Algebra ℚ R] in
lemma orig_adj_low (z:AffineB.Labels R) : lowSpace (AffineB.adj z) := by
  constructor
  · unfold AffineB.adj lin4 lin2;compute_degree!
  · simp [AffineB.adj,lin4,lin2,coeff_C_mul,coeff_X_pow]
omit [Nontrivial R] [Algebra ℚ R] in
lemma orig_term_low (z:AffineB.Labels R) : lowSpace (AffineB.term z) := by
  constructor
  · unfold AffineB.term lin4 lin2;compute_degree!
  · simp [AffineB.term,lin4,lin2,coeff_C_mul,coeff_X_pow]
omit [Nontrivial R] [Algebra ℚ R] in
lemma orig_res_low (z:AffineB.Labels R) : lowSpace (AffineB.residual z) := by
  constructor
  · unfold AffineB.residual lin4 lin2;compute_degree!
  · simp [AffineB.residual,lin4,lin2,coeff_C_mul,coeff_X_pow]

omit [Nontrivial R] [Algebra ℚ R] in
lemma orig_seventh (z:AffineB.Labels R) :
    (AffineB.twelfth z).coeff 7=(AffineB.octic z).coeff 3+
      (AffineB.octic z).coeff 6*(AffineB.twelfth z).coeff 9+
      (AffineB.octic z).coeff 5*(AffineB.twelfth z).coeff 10-
      2*(AffineB.octic z).coeff 6*(AffineB.octic z).coeff 5 := by
  simp only [AffineB.twelfth,AffineB.octic,lin4,lin2,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num [AffineB.seventh]

omit [Algebra ℚ R] in
lemma orig_quot {z:AffineB.Labels R} :
    AffineB.F z /ₘ AffineB.twelfth z =
      AffineB.octic z*(AffineB.twelfth z+C (z 5)*AffineB.octic z+AffineB.adj z)+AffineB.term z := by
  have hD:=AffineB.twelfth_top z
  have hC:=AffineB.octic_top z
  have hR : (C (z 10)*AffineB.octic z+AffineB.residual z).natDegree≤8 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hC.degree.le) ((orig_res_low z).1.trans (by decide))
  exact (div_modByMonic_unique _ _ hD.monic
    ⟨by unfold AffineB.F;ring,degree_lt_of_bound hR hD.monic hD.degree (by decide)⟩).1

omit [Algebra ℚ R] in
lemma orig_rem {z:AffineB.Labels R} :
    AffineB.F z %ₘ AffineB.twelfth z = C (z 10)*AffineB.octic z+AffineB.residual z := by
  have hD:=AffineB.twelfth_top z
  have hC:=AffineB.octic_top z
  have hR : (C (z 10)*AffineB.octic z+AffineB.residual z).natDegree≤8 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hC.degree.le) ((orig_res_low z).1.trans (by decide))
  exact (div_modByMonic_unique (AffineB.octic z*(AffineB.twelfth z+C (z 5)*AffineB.octic z+AffineB.adj z)+AffineB.term z) _ hD.monic
    ⟨by unfold AffineB.F;ring,degree_lt_of_bound hR hD.monic hD.degree (by decide)⟩).2

omit [Algebra ℚ R] in
lemma orig_vp_split {z:AffineB.Labels R} :
    let C8:=AffineB.octic z
    let D:=AffineB.twelfth z
    let H:= C (z 5)*C8*C8+C8*AffineB.adj z+AffineB.term z
    vOf (AffineB.F z) D = C8+H /ₘ D ∧ pOf (AffineB.F z) D=H %ₘ D := by
  dsimp only
  unfold vOf pOf
  rw [orig_quot]
  have he : AffineB.octic z*(AffineB.twelfth z+C (z 5)*AffineB.octic z+AffineB.adj z)+AffineB.term z =
      AffineB.twelfth z*AffineB.octic z+(C (z 5)*AffineB.octic z*AffineB.octic z+AffineB.octic z*AffineB.adj z+AffineB.term z) := by ring
  rw [he,add_divByMonic,mul_divByMonic_cancel_left _ (AffineB.twelfth_top z).monic,add_modByMonic,
    self_mul_modByMonic (AffineB.twelfth_top z).monic,zero_add]
  exact ⟨rfl,rfl⟩

omit [Algebra ℚ R] in
lemma orig_w_l7 (z:AffineB.Labels R) :
    let C8:=AffineB.octic z
    let D:=AffineB.twelfth z
    let _W:=D /ₘ C8
    (D %ₘ C8).coeff 7=0 := by
  dsimp only
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  let W:=D /ₘ C8
  let L:=D %ₘ C8
  have hC:=AffineB.octic_top z
  have hD:=AffineB.twelfth_top z
  have hW:=div_centered hD hC (by decide) (by decide)
  have hL:=rem_bound (p:=D) hC.monic hC.degree (by decide : 0<8)
  have h:= (modByMonic_add_div D C8).symm
  change D=L+C8*W at h
  obtain ⟨h10,h9,h7⟩:=VW_slots hC hW
  change (C8*W).coeff 10=C8.coeff 6+W.coeff 2 at h10
  change (C8*W).coeff 9=C8.coeff 5+W.coeff 1 at h9
  change (C8*W).coeff 7=C8.coeff 3+C8.coeff 6*W.coeff 1+C8.coeff 5*W.coeff 2 at h7
  have hD10:=congrArg (fun p:R[X]=>p.coeff 10) h
  have hD9:=congrArg (fun p:R[X]=>p.coeff 9) h
  have hD7:=congrArg (fun p:R[X]=>p.coeff 7) h
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hL.trans (by decide)),zero_add,h10] at hD10
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hL.trans (by decide)),zero_add,h9] at hD9
  rw [coeff_add,h7] at hD7
  have hse:=orig_seventh z
  change D.coeff 7=C8.coeff 3+C8.coeff 6*D.coeff 9+C8.coeff 5*D.coeff 10-2*C8.coeff 6*C8.coeff 5 at hse
  rw [hD10,hD9] at hse
  change L.coeff 7=0
  linear_combination hse-hD7

omit [Algebra ℚ R] in
lemma orig_csquare {z:AffineB.Labels R} :
    let C8:=AffineB.octic z
    let D:=AffineB.twelfth z
    let W:=D /ₘ C8
    (C8*C8-D*wbar C8 W).natDegree≤12 ∧ (C8*C8-D*wbar C8 W).coeff 11=hVW C8 W := by
  dsimp only
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  let W:=D /ₘ C8
  let L:=D %ₘ C8
  let K:=C8-W*wbar C8 W
  have hC:=AffineB.octic_top z
  have hD:=AffineB.twelfth_top z
  have hW:=div_centered hD hC (by decide) (by decide)
  have hL:=rem_bound (p:=D) hC.monic hC.degree (by decide : 0<8)
  have hL6 : L.natDegree≤6 := degree_drop_of_coeff (Nat.le_of_lt_succ hL) (orig_w_l7 z) (by decide)
  obtain ⟨hK,hK3⟩:=wbar_mul_slots hC hW
  have hDe: D=C8*W+L := by rw [←modByMonic_add_div D C8,add_comm]
  have he : C8*C8-D*wbar C8 W=C8*K-L*wbar C8 W := by
    nth_rw 1 [hDe];unfold K;ring
  have hCK : (C8*K).natDegree≤12 := natDegree_mul_le.trans (by change (AffineB.octic z).natDegree+K.natDegree≤12;rw [hC.degree];exact Nat.add_le_add_left hK 8)
  have hLW : (L*wbar C8 W).natDegree≤10 := natDegree_mul_le.trans (by have:=wbar_bound C8 W;omega)
  change (C8*C8-D*wbar C8 W).natDegree≤12 ∧ (C8*C8-D*wbar C8 W).coeff 11=hVW C8 W
  rw [he]
  refine ⟨bound_sub_same hCK (hLW.trans (by decide)),?_⟩
  rw [coeff_sub,coeff_eq_zero_above hLW (by decide),sub_zero,show (11:ℕ)=8+4-1 by decide,
    coeff_mul_next_bound hC.degree.le hK (by decide) (by decide),hC.top,hC.prev (by decide),hK3]
  simp
  rfl

omit [Algebra ℚ R] in
/-- The original raw double quotient differs from the octic by a degree
four correction with exactly the original high slots; constant recovered
without dividing any geometric pivot. -/
lemma orig_vd_formula {z : AffineB.Labels R} :
    let Y:=AffineB.F z
    let C8:=AffineB.octic z
    let D:=AffineB.twelfth z
    let Wc:=D /ₘ C8
    let Vd:=vOf Y D
    ∃ q : R, Vd=C8+lowCorr C8 Wc (z 5) q := by
  dsimp only
  let Y:=AffineB.F z
  let C8:=AffineB.octic z
  let D:=AffineB.twelfth z
  let Wc:=D /ₘ C8
  let K:=C (z 5)*(C8*C8-D*wbar C8 Wc)+C8*AffineB.adj z+AffineB.term z
  have hC:=AffineB.octic_top z
  have hD:=AffineB.twelfth_top z
  have hK : K.natDegree≤12 := by
    have h1 : (C (z 5)*(C8*C8-D*wbar C8 Wc)).natDegree≤12 := (natDegree_C_mul_le ..).trans (orig_csquare (z:=z)).1
    have h2 : (C8*AffineB.adj z).natDegree≤12 := natDegree_mul_le.trans (by rw [hC.degree];have := (orig_adj_low z).1;omega)
    exact bound_add_same (bound_add_same h1 h2) ((orig_term_low z).1.trans (by decide))
  have hq : (K /ₘ D).natDegree≤0 := by rw [natDegree_divByMonic _ hD.monic,hD.degree];omega
  have he : K /ₘ D = C ((K /ₘ D).coeff 0) := by
    ext j
    by_cases hj:j=0
    · subst j;simp
    · rw [coeff_eq_zero_above hq (by omega),coeff_C,ite_eq_right hj]
  refine ⟨(K /ₘ D).coeff 0,?_⟩
  rw [(orig_vp_split (z:=z)).1]
  have hH : C (z 5)*C8*C8+C8*AffineB.adj z+AffineB.term z = D*(C (z 5)*wbar C8 Wc)+K := by
    unfold K;ring
  change C8 + (C (z 5)*C8*C8+C8*AffineB.adj z+AffineB.term z) /ₘ D = C8 + lowCorr C8 Wc (z 5) ((K /ₘ D).coeff 0)
  rw [hH,add_divByMonic,mul_divByMonic_cancel_left _ hD.monic,he,lowCorr]
  simp

#print axioms orig_vd_formula
end
end MultiplicationBudget.BRowBridge
