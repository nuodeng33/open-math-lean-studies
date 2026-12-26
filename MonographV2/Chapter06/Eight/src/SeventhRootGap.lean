import TenPlaneHistories
/-! SYNTHESIS §1 and EIGHT-FLAGS §2. Coefficient form of the seventh-root
obstruction, without requiring a choice of Laurent coordinates. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096

def levels (t : ℝ) (H : ℝ[X]) : Reg := augment (alignedRows 1 t) H
def jet2 (t : ℝ) (H : ℝ[X]) (k : ℕ) (p : ℝ[X]) : Prop :=
  ∃ c : ℝ, ∃ A ∈ alignedRows 1 t, ∃ B ∈ alignedRows 2 t, ∃ R : ℝ[X],
    R.natDegree≤8*k+4 ∧ p=C c*H^(k+2)+A*H^(k+1)+B*H^k+R

private theorem jet_add {t H k p q} (hp : jet2 t H k p) (hq : jet2 t H k q) : jet2 t H k (p+q) := by
  obtain ⟨a,A,ha,B,hb,R,hr,rfl⟩ := hp
  obtain ⟨b,U,hu,V,hv,S,hs,rfl⟩ := hq
  exact ⟨a+b,A+U,(alignedRows 1 t).add_mem ha hu,B+V,(alignedRows 2 t).add_mem hb hv,R+S,
    (natDegree_add_le ..).trans (max_le hr hs),by rw [map_add];ring⟩

private theorem level_spec {t H p} (h : p∈levels t H) : ∃ a : ℝ, ∃ A∈alignedRows 1 t, p=C a*H+A := by
  obtain ⟨A,ha,a,rfl⟩ := mem_augment.mp h
  exact ⟨a,A,ha,by rw [smul_eq_C_mul,add_comm]⟩

private theorem jet_base {t H p} (hp : p∈(levels t H)^2) : jet2 t H 0 p := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp ?_ (fun _ _ => jet_add)
  intro p hp q hq
  obtain ⟨a,A,ha,rfl⟩ := level_spec hp
  obtain ⟨b,B,hb,rfl⟩ := level_spec hq
  refine ⟨a*b,C a*B+C b*A,(alignedRows 1 t).add_mem (mul_C_mem _ hb) (mul_C_mem _ ha),
    A*B,aligned_mul (i:=1) (j:=1) (by decide) (by decide) ha hb,0,by simp,?_⟩
  rw [map_mul];ring

private theorem jet_mul {t H k p q} (hH : H.natDegree=8)
    (hp : jet2 t H k p) (hq : q∈levels t H) : jet2 t H (k+1) (p*q) := by
  obtain ⟨a,A,ha,B,hb,R,hr,rfl⟩ := hp
  obtain ⟨c,U,hu,rfl⟩ := level_spec hq
  have hb8 : B.natDegree≤8 := (aligned_iff.mp hb).1
  have hu4 : U.natDegree≤4 := (aligned_iff.mp hu).1
  have hh : (H^k).natDegree=8*k := by rw [natDegree_pow,hH,Nat.mul_comm]
  have d1 := (natDegree_mul_le (p:=R) (q:=C c*H)).trans (Nat.add_le_add hr ((natDegree_C_mul_le ..).trans hH.le))
  have d2 := (natDegree_mul_le (p:=R) (q:=U)).trans (Nat.add_le_add hr hu4)
  have d3 := (natDegree_mul_le (p:=B*H^k) (q:=U)).trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add hb8 hh.le)) hu4)
  refine ⟨a*c,C a*U+C c*A,(alignedRows 1 t).add_mem (mul_C_mem _ hu) (mul_C_mem _ ha),
      C c*B+A*U,(alignedRows 2 t).add_mem (mul_C_mem _ hb) (aligned_mul (i:=1) (j:=1) (by decide) (by decide) ha hu),
      R*(C c*H)+R*U+B*H^k*U,(natDegree_add_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le (by omega) (by omega))) (by omega)),?_⟩
  simp only [pow_succ,map_mul]
  ring

theorem power_jet {t H} (hH : H.natDegree=8) (k : ℕ) {p : ℝ[X]}
    (hp : p ∈ (levels t H)^(k+2)) : jet2 t H k p := by
  induction k generalizing p with
  | zero => exact jet_base hp
  | succ k ih =>
    rw [show k.succ+2=(k+2)+1 by omega,pow_succ] at hp
    exact Submodule.mul_induction_on hp (fun _ ha _ hb => jet_mul hH (ih ha) hb) (fun _ _ => jet_add)
private theorem binomial_tail {H U : ℝ[X]} (hH : H.natDegree=8) (hU : U.natDegree≤4) :
    ∃ E : ℝ[X], E.natDegree≤44 ∧
      (H+U)^7=H^7+7*H^6*U+21*H^5*U^2+E := by
  have grow (c : ℝ) (i j : ℕ) (h : 8*i+4*j≤44) :
      C c*H^i*U^j ∈ belowRow 44 := by
    apply below_iff.mpr
    apply natDegree_mul_le.trans
    exact (Nat.add_le_add (natDegree_C_mul_le c (H^i)) le_rfl).trans
      (by rw [natDegree_pow,natDegree_pow,hH];nlinarith [Nat.mul_le_mul_left j hU])
  let E := C 35*H^4*U^3+C 35*H^3*U^4+C 21*H^2*U^5+C 7*H^1*U^6+C 1*H^0*U^7
  have he : E∈belowRow 44 := (belowRow 44).add_mem ((belowRow 44).add_mem
    ((belowRow 44).add_mem ((belowRow 44).add_mem (grow 35 4 3 (by decide)) (grow 35 3 4 (by decide)))
      (grow 21 2 5 (by decide))) (grow 7 1 6 (by decide))) (grow 1 0 7 (by decide))
  exact ⟨E,below_iff.mp he,by simp only [E,map_ofNat,map_one];ring⟩

private theorem cancel_centered_top {t : ℝ} {H D : ℝ[X]} (hd : D∈alignedRows 2 t)
    (hh : H∈alignedRows 2 t) (hm : H.Monic) (hdeg : H.natDegree=8) :
    (D-C (D.coeff 8)*H).natDegree≤6 := by
  have h := (alignedRows 2 t).sub_mem hd (mul_C_mem (D.coeff 8) hh)
  have z8 : (D-C (D.coeff 8)*H).coeff 8=0 := by
    rw [coeff_sub,coeff_C_mul,show H.coeff 8=1 from hdeg ▸ hm.coeff_natDegree,mul_one,sub_self]
  have z7 : (D-C (D.coeff 8)*H).coeff 7=0 := by
    rw [(aligned_iff.mp h).2]; simp only [show 4*2=8 by decide,z8,mul_zero]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases (show 8<j ∨ j=7 ∨ j=8 by omega) with h'|rfl|rfl
  · exact coeff_eq_zero_of_natDegree_lt ((aligned_iff.mp h).1.trans_lt h')
  · exact z7
  exact z8

/-- Leading normalized degree-56 datum in the original seventh filtration
has a degree-eight monic seventh root accurate through degree 47. -/
theorem seventh_approximation {t : ℝ} {H Y : ℝ[X]} (hm : H.Monic) (hH : H.natDegree=8)
    (hal : H∈alignedRows 2 t) (hY : Y∈(levels t H)^7) (ym : Y.Monic) (yd : Y.natDegree=56) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree=8 ∧ (Y-Q^7).natDegree≤46 := by
  obtain ⟨c,A,ha,B,hb,R,hr,eq⟩ := power_jet hH 5 hY
  change R.natDegree≤44 at hr
  change Y=C c*H^7+A*H^6+B*H^5+R at eq
  have a4 : A.natDegree≤4 := (aligned_iff.mp ha).1
  have b8 : B.natDegree≤8 := (aligned_iff.mp hb).1
  have Hdeg (k : ℕ) : (H^k).natDegree=8*k := by rw [natDegree_pow,hH,Nat.mul_comm]
  have a52 := natDegree_mul_le (p:=A) (q:=H^6) |>.trans (Nat.add_le_add a4 (Hdeg 6).le)
  have b48 := natDegree_mul_le (p:=B) (q:=H^5) |>.trans (Nat.add_le_add b8 (Hdeg 5).le)
  have topY := yd ▸ ym.coeff_natDegree
  rw [eq,coeff_add,coeff_add,coeff_add,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (a52.trans_lt (by decide : 4+8*6<56)),
    coeff_eq_zero_of_natDegree_lt (b48.trans_lt (by decide : 8+8*5<56)),
    coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by decide))] at topY
  have ht : (H^7).coeff 56=1 := (show (H^7).natDegree=56 from Hdeg 7) ▸ (hm.pow 7).coeff_natDegree
  rw [ht] at topY
  have one : c=1 := by simpa only [mul_one,add_zero] using topY
  subst c
  let P := C (1/7:ℝ)*A
  have hP : P ∈ alignedRows 1 t := mul_C_mem _ ha
  have dp : P.natDegree≤4 := (aligned_iff.mp hP).1
  have aeq : A=7*P := by
    change A=C (7:ℝ)*(C (1/7 : ℝ)*A)
    rw [←mul_assoc,←map_mul];norm_num
  let D := B - C (21:ℝ)*(P*P)
  have hD : D∈alignedRows 2 t := (alignedRows 2 t).sub_mem hb
    (mul_C_mem _ (aligned_mul (i:=1) (j:=1) (by decide) (by decide) hP hP))
  let r := D.coeff 8/7
  let U := P+C r
  have hU : U.natDegree≤4 := (natDegree_add_le ..).trans (max_le dp (by simp))
  obtain ⟨E,ed,he⟩ := binomial_tail hH hU
  have hd6 := cancel_centered_top hD hal hm hH
  have dr : C (D.coeff 8) = 7 * C r := by
    change C (D.coeff 8) = C (7:ℝ)*C (D.coeff 8/7);rw [←map_mul];congr 1; ring
  let V := D-C (D.coeff 8)*H
  let L := (C 21)*(H^5)*(2*(C r)*P+(C r)^2)
  have dl : L.natDegree≤44 := by
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add ((natDegree_C_mul_le ..).trans (Hdeg 5).le) (natDegree_add_le ..)).trans
    have z1 : ((2:ℝ[X])*C r*P).natDegree≤4 := by
      change (C (2:ℝ)*C r*P).natDegree≤4
      rw [←map_mul];exact (natDegree_C_mul_le ..).trans dp
    have z2 : ((C r)^2).natDegree≤4 := by simp
    omega
  have e : Y-(H+U)^7= V*H^5+(R-L-E) := by
    rw [eq,he,aeq]; dsimp only [U,V,L]; rw [dr];dsimp only [D];simp only [map_ofNat,map_one];ring
  have small : (R-L-E).natDegree≤44 :=
    (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le hr dl)) ed)
  have hdQ : (H+U).natDegree=8 := (natDegree_add_eq_left_of_natDegree_lt
    (hU.trans_lt (by omega))).trans hH
  have hmQ : (H+U).Monic := by
    change (H+U).leadingCoeff=1
    rw [←coeff_natDegree,hdQ,coeff_add,coeff_eq_zero_of_natDegree_lt (hU.trans_lt (by decide)),add_zero]
    exact hH ▸ hm.coeff_natDegree
  refine ⟨H+U,hmQ,hdQ,?_⟩
  rw [e]
  exact (natDegree_add_le ..).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hd6 (Hdeg 5).le)) (small.trans (by decide)))

/-- Monicity pays for the eighth coefficient of Q; the residual contributes
only degrees zero through 46. Counting does not include the unknown cut H. -/
theorem seventh_approx_dependent {Y Q R : ℝ[X]} {c : ℝ} (hd : Q.natDegree=8)
    (hm : Q.Monic) (hr : R.natDegree≤46) (hy : Y=C c*(Q^7+R)) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57 => Y.coeff i.val) := by
  let u := recordRows {c} (Finset.range 8) Q
  let v := recordRows u (Finset.range 47) R
  have hs : ({c}:Finset ℝ) ⊆ u := incl_record ..
  have hv : u⊆v := incl_record ..
  have hQ : Known u Q := by
    intro j
    rcases lt_trichotomy j 8 with hj|rfl|hj
    · exact record_known _ _ (Finset.mem_range.mpr hj)
    · rw [←hd,hm.coeff_natDegree]; exact (scalars _).one_mem
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)];exact (scalars _).zero_mem
  have hR : Known v R := by
    intro j
    by_cases hj : j<47
    · exact record_known _ _ (Finset.mem_range.mpr hj)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree<j)];exact (scalars _).zero_mem
  have hC : c∈scalars v := scalar_recorded ((hs.trans hv) (Finset.mem_singleton_self _))
  have hpow (k : ℕ) : Known v (Q^k) := by
    induction k with
    | zero => rw [pow_zero]; simpa using (known_X_pow v 0)
    | succ n ih => rw [pow_succ]; exact ih.mul (hQ.mono hv)
  have hY : Known v Y := hy ▸ ((hpow 7).add hR).scale hC
  have cu := record_size {c} (Finset.range 8) Q
  have cv := record_size u (Finset.range 47) R
  change u.card ≤ _ at cu
  change v.card ≤ _ at cv
  simp only [Finset.card_singleton,Finset.card_range] at cu cv
  intro h
  have H := independent_cost h hY
  omega

theorem seventh_level_dependent {t : ℝ} {H Y : ℝ[X]} (hm : H.Monic) (hH : H.natDegree=8)
    (hal : H∈alignedRows 2 t) (hY : Y∈(levels t H)^7) (yd : Y.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57 => Y.coeff i.val) := by
  let c := Y.coeff 56
  have yn : Y≠0 := by rintro rfl; simp at yd
  have cn : c≠0 := by change Y.coeff 56≠0; rw [←yd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr yn
  let P := C c⁻¹*Y
  have dh : P.natDegree=56 := (natDegree_C_mul (inv_ne_zero cn)).trans yd
  have mh : P.Monic := by
    change P.leadingCoeff=1
    rw [←coeff_natDegree,dh]
    exact (coeff_C_mul ..).trans (inv_mul_cancel₀ cn)
  obtain ⟨Q,mq,dq,dr⟩ := seventh_approximation hm hH hal (mul_C_mem c⁻¹ hY) mh dh
  apply seventh_approx_dependent (c:=c) dq mq dr
  rw [add_sub_cancel,←mul_assoc,←map_mul,mul_inv_cancel₀ cn,map_one,one_mul]

#print axioms power_jet
#print axioms seventh_approximation
#print axioms seventh_approx_dependent
#print axioms seventh_level_dependent
end
end MF25.ChapterSix.RealHistory
