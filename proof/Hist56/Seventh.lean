module
public import Hist56.Planes

@[expose] public section

-- TenPlaneHistories.lean
section
/-! For EIGHT-FLAGS rows #19/#20 the repeated 16+16 product has new
pivot 24. Its missing row 28 recovers one input coefficient at pivot 12
over the previous space. This is the literal BELLMAN §1(2) forced-row rule. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
private def U32 : Finset ℕ := {0,1,2,4,8,12,16,32}
private def D24 : Finset ℕ := insert 24 U32
private def pre32 (b : ℕ) : GateWord := (16,16,32)::upperPlane b
private def pre24 (b : ℕ) : GateWord := (16,16,24)::pre32 b
private theorem piv32 (b : ℕ) : gatePivots (pre32 b) = U32 := by
  change gatePivots (pre32 0) = U32; decide
private theorem piv24 (b : ℕ) : gatePivots (pre24 b) = D24 := congrArg (insert 24) (piv32 b)
private theorem fund32 {V b} (h : GateHistory (pre32 b) V) : Funded V U32 24 := by
  have H := continue_funding [(16,16,32)] (upperPlane b) (k:=14) (fun _ h=>upper_plane_funding h) h
  change Funded V (gatePivots (pre32 b)) (14+suffixCharge [(16,16,32)] (upperPlane b)) at H
  rw [piv32] at H
  exact (show 14+suffixCharge [(16,16,32)] (upperPlane b)=24 from by change 14+suffixCharge [(16,16,32)] (upperPlane 0)=24; decide) ▸ H

private def missing12 : Finset ℕ := {1,2,4,8}
private theorem pair_known {V W e u s} {f g : ℝ[X]} (old : GateRows V U32 e)
    (rec : Recorded s U32 e) (nw : GateRows W D24 u) (hVW : V≤W) (hm : f*g∈W)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=16) (dg : g.natDegree=16) :
    ∃ t : Finset ℝ, s ⊆ t ∧ Known t (f*g) ∧ t.card≤s.card+9 := by
  let t₁ := recordRows s (lowInputs U32 16) f
  let t := recordRows t₁ missing12 g
  have ht₁ : s ⊆ t₁ := incl_record ..
  have ht₂ : t₁ ⊆ t := incl_record ..
  have ht := ht₁.trans ht₂
  have rec' := rec.mono ht
  have fk : Known t f := (rec.operand old hf).mono (by rw [df];exact ht₂)
  have g12 := old.column (by decide : 12∈U32)
  have h32 := old.column (by decide : 32∈U32)
  have H : SameRow W 32 (f*g) :=
    ⟨hm,hf.monic.mul hg.monic,by rw [hf.monic.natDegree_mul hg.monic,df,dg]⟩
  have T : SameRow W 32 (e 32) := ⟨hVW h32.mem,h32.normal,h32.degree⟩
  have he := H.difference T nw
  have dprev : previous D24 32=24 := by decide
  rw [dprev] at he
  have force : (f*g).coeff 28 = (e 32).coeff 28 := by
    exact sub_eq_zero.mp (show (f*g-e 32).coeff 28=0 from coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide)))
  let v := g-C (g.coeff 12)* e 12
  have hv : v∈V := V.sub_mem hg.mem (mul_C_mem _ g12.mem)
  have vk : Known t v := by
    apply rec'.recover old hv
    intro j hj
    change (g-C (g.coeff 12)* e 12).coeff j ∈ scalars t
    rw [coeff_sub,coeff_C_mul,old.diagonal 12 (by decide : 12∈U32) j hj]
    by_cases he : 12=j
    · subst j; simp
    rw [ite_eq_right he,mul_zero,sub_zero]
    by_cases h0 : j=0
    · subst j;rw [hg.vanishes];exact (scalars _).zero_mem
    by_cases h16 : j=16
    · subst j;rw [←dg,hg.monic.coeff_natDegree];exact (scalars _).one_mem
    by_cases hhigh : 16<j
    · rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt hhigh)];exact (scalars _).zero_mem
    exact record_known _ _ (show j∈missing12 by
      simp only [U32,Finset.mem_insert,Finset.mem_singleton] at hj
      simp only [missing12,Finset.mem_insert,Finset.mem_singleton];omega)
  have ft : (f*e 12).coeff 28=1 := by
    have m := hf.monic.mul g12.normal
    have d : (f*e 12).natDegree=28 := by rw [hf.monic.natDegree_mul g12.normal,df,g12.degree]
    exact d ▸ m.coeff_natDegree
  have id : f*g = f*v+C (g.coeff 12)*(f*e 12) := by dsimp [v];ring
  rw [id,coeff_add,coeff_C_mul,ft,mul_one] at force
  have yn : g.coeff 12 ∈ scalars t := by
    rw [show g.coeff 12 = (e 32).coeff 28-(f*v).coeff 28 by linarith only [force]]
    exact (scalars _).sub_mem (rec' 32 (by decide) 28) ((fk.mul vk) 28)
  have gm : g = v+C (g.coeff 12)* e 12 := (sub_add_cancel ..).symm
  have gk : Known t g := gm ▸ vk.add ((rec' 12 (by decide)).scale yn)
  have c₁ : (lowInputs U32 16).card=5 := by decide
  have c₂ : missing12.card=4 := by decide
  have ht1 : t₁.card ≤s.card+5 := c₁ ▸ record_size s (lowInputs U32 16) f
  have ht2 : t.card ≤t₁.card+4 := c₂ ▸ record_size t₁ missing12 g
  exact ⟨t,ht,fk.mul gk,by omega⟩
private theorem repeat24_funded {W b} (h : GateHistory (pre24 b) W) : Funded W D24 33 := by
  cases h with
  | @push _ V f g _ _ _ hh hf hg df dg hn _ pay =>
    obtain ⟨e,s,old,rec,hc⟩ := fund32 hh
    obtain ⟨u,_,nw,_,_⟩ := pay
    rw [show gatePivots ((16,16,24)::pre32 b)=D24 from piv24 b] at nw
    obtain ⟨t,ht,fk,ts⟩ := pair_known old rec nw le_sup_left (new_mem V (f*g)) hf hg df dg
    let k := (rowRemainder U32 e (f*g)).natDegree
    obtain ⟨_,_,_,_,new'⟩ := old.new_column hn
    have h24 := nw.column (by decide : 24∈D24)
    have hnew := new'.shape (u 24) h24.mem h24.normal.ne_zero
    rw [h24.degree] at hnew
    have eq : 24=k := (Finset.mem_insert.mp hnew).resolve_right (by decide)
    have H : Funded (augment V (f*g)) (insert k U32) 33 :=
      ⟨_,t,new',(rec.mono ht).with_column ((rec.mono ht).pay_product fk) _,by omega⟩
    rw [←eq] at H
    exact H

private theorem last_two {b V} (h : GateHistory (tail19++upperPlane b) V) {p : ℝ[X]}
    (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have hpre (W : Reg) (hh : GateHistory (pre24 b) W) : Funded W (gatePivots (pre24 b)) 33 :=
    (piv24 b).symm ▸ repeat24_funded hh
  have H := continue_funding [(32,24,56)] (pre24 b) hpre h
  have hB := (actual_end_test H hp hd (by decide) hi).2
  have B : 33+suffixCharge [(32,24,56)] (pre24 b) +
       ((gatePivots ([(32,24,56)]++pre24 b)).filter (fun i=>i≤56)).card=56 := by
    change 33+suffixCharge [(32,24,56)] (pre24 0) +
       ((gatePivots ([(32,24,56)]++pre24 0)).filter (fun i=>i≤56)).card=56
    decide +kernel
  omega

def lowerFour : Finset GateWord := {tail33++e6s 4 4,tail33++e6s 4 2,
                                    tail50++e6s 4 4,tail50++e6s 4 2}
def tenPlaneWords : Finset GateWord := lowerFour ∪ upperResolved ∪ {tail19++upperPlane 8,tail19++upperPlane 4}

theorem ten_plane_words_card : tenPlaneWords.card=10 := by decide +kernel

theorem ten_plane_closure_thin : Thin (wordUnion56 tenPlaneWords) := by
  apply finite_history_family_thin
  intro l hl V hh p hp hd
  simp only [tenPlaneWords,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with ((h|h)|h|h)
  · apply four_plane_histories_no_independent_output (l:=l) _ hh hp hd
    simp only [lowerFour,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> constructor
  · exact upper_four_no_independent h hh hp hd
  · subst l;exact last_two hh hp hd
  · subst l;exact last_two hh hp hd

theorem ten_plane_closure_null : MeasureTheory.volume (closure (wordUnion56 tenPlaneWords))=0 :=
  ten_plane_closure_thin.null

theorem ten_plane_closure_empty : interior (closure (wordUnion56 tenPlaneWords))=∅ :=
  ten_plane_closure_thin.empty

#print axioms repeat24_funded
#print axioms ten_plane_words_card
#print axioms ten_plane_closure_thin
#print axioms ten_plane_closure_null
#print axioms ten_plane_closure_empty
end
end MF25.ChapterSix.RealHistory
end

-- SeventhRootGap.lean
section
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
end

-- TwelveSeventhHistories.lean
section
/-! EIGHT-FLAGS §2: recover weighted membership of actual products from a
chronological history. At a repeated square compare to a saved genuine
old product, even if unrelated higher pivots were created in between. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096

def weight8 (n : ℕ) := (n+7)/8
theorem wmono {a b : ℕ} (h : a≤b) : weight8 a≤weight8 b :=
  Nat.div_le_div_right (by omega : a+7≤b+7)

def Control (F V : Reg) := ∀ p∈V, p∈F^(weight8 p.natDegree)

theorem raised {F : Reg} {i j : ℕ} (h1 : (1:ℝ[X])∈F) (h : i≤j) : F^i≤F^j :=
  pow_le_pow_right (Submodule.one_le.mpr h1) h

theorem product_level {F : Reg} {i j k : ℕ} {p q : ℝ[X]} (h1 : (1:ℝ[X])∈F)
    (hp : p∈F^i) (hq : q∈F^j) (h : i+j≤k) : p*q∈F^k := by
  apply raised h1 h
  rw [pow_add]
  exact Submodule.mul_mem_mul hp hq

private theorem start_cut {V} (hh : GateHistory e8s V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧
       Control (levels t H) V := by
  cases hh with
  | @push _ E f g _ _ _ prev hf hg df dg _ _ _ =>
    obtain ⟨e,_,rows,_,_⟩ := prev.funded
    let t := quarticSlope e
    have he : E≤alignedRows 1 t := by
      intro p hp
      exact rows.align4 (by decide) (by decide) hp
        (prev.cap (by decide : ∀ j∈gatePivots e4s,j≤4) p hp)
    let H := f*g
    have hm : H.Monic := hf.monic.mul hg.monic
    have hd : H.natDegree=8 := by rw [show H=f*g from rfl,hf.monic.natDegree_mul hg.monic,df,dg]
    have k2 : H∈alignedRows 2 t := aligned_mul (i:=1) (j:=1) (by decide) (by decide) (he hf.mem) (he hg.mem)
    have hV : augment E H≤levels t H := augment_le (he.trans le_sup_left) (new_mem _ _)
    have h1 : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
    refine ⟨t,H,hm,hd,k2,?_⟩
    intro p hp
    by_cases hz : p.natDegree=0
    · change p∈(levels t H)^(weight8 p.natDegree)
      rw [hz,show weight8 0=0 by decide,pow_zero,Submodule.one_eq_span,
        eq_C_of_natDegree_eq_zero hz]
      exact Submodule.mem_span_singleton.mpr ⟨p.coeff 0,by simp [smul_eq_C_mul]⟩
    apply raised h1 (show 1≤weight8 p.natDegree by unfold weight8;omega)
    rw [pow_one];exact hV hp

theorem high_preserve {F V W : Reg} {D : Finset ℕ} {e u : ℕ→ℝ[X]} {z : ℕ}
    {q : ℝ[X]} (hg : GateRows V D e) (nw : GateRows W (insert z D) u)
    (hW : W=augment V q) (hdeg : q.natDegree=z) (hq : q∈F^(weight8 z))
    (hF : (1:ℝ[X])∈F) (hV : Control F V) : Control F W := by
  intro p hp
  have hle : V≤W := hW ▸ le_sup_left
  by_cases h : p.natDegree<z
  · exact hV _ ((pivot_slice_stable hg nw hle h).mp hp)
  obtain ⟨P,hP,a,e'⟩ := mem_augment.mp (hW ▸ hp)
  have hl : P.natDegree≤p.natDegree := by
    have ee : P=p-a • q := by rw [←e',add_sub_cancel_right]
    conv_lhs => rw [ee,smul_eq_C_mul]
    exact (natDegree_sub_le ..).trans (max_le le_rfl ((natDegree_C_mul_le a q).trans (hdeg.trans_le (Nat.le_of_not_gt h)))) 
  have hh := (F^(weight8 p.natDegree)).add_mem
    (raised hF (wmono hl) (hV _ hP)) ((F^(weight8 p.natDegree)).smul_mem a (raised hF (wmono (by omega)) hq))
  exact e' ▸ hh

theorem old_pair (a : ℕ) {l V} (h : GateHistory l V) (hi : (a,a,2*a) ∈ l) :
    ∃ p q : ℝ[X], SameRow V a p ∧ SameRow V a q ∧ p*q∈V := by
  induction h with
  | start => simp at hi
  | @push l W p q b c z prev hp hq dp dq hn m _ ih =>
    rcases List.mem_cons.mp hi with E|hin
    · have e := Prod.mk.inj E
      rcases e with ⟨rfl,e⟩
      rcases Prod.mk.inj e with ⟨rfl,_⟩
      exact ⟨p,q,⟨old_mem hp.mem,hp.monic,dp⟩,⟨old_mem hq.mem,hq.monic,dq⟩,new_mem _ _⟩
    obtain ⟨f,g,hf,hg,hm⟩ := ih hin
    exact ⟨f,g,⟨old_mem hf.mem,hf.normal,hf.degree⟩,⟨old_mem hg.mem,hg.normal,hg.degree⟩,old_mem hm⟩
def stepTest (l : GateWord) (a b z : ℕ) : Prop :=
  (z=a+b ∧ weight8 a+weight8 b≤weight8 z) ∨
  (b=a ∧ (a,a,2*a)∈l ∧ weight8 a+weight8 (previous (gatePivots l) a)≤weight8 z ∧
    weight8 (a+previous (gatePivots l) a)≤weight8 z)
instance (l : GateWord) (a b z : ℕ) : Decidable (stepTest l a b z) := by unfold stepTest; infer_instance

theorem step_control {F : Reg} (hF : (1:ℝ[X])∈F)
    {l V a b z} {f g : ℝ[X]} (prev : GateHistory l V)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=a) (dg : g.natDegree=b)
    (hn : f*g∉V) (hnew : Funded (augment V (f*g)) (insert z (gatePivots l))
      (gateSpent ((a,b,z)::l))) (hz : z∉gatePivots l) (ctrl : Control F V)
    (test : stepTest l a b z) : Control F (augment V (f*g)) := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  obtain ⟨u,_,nw,_,_⟩ := hnew
  have hf' : f∈F^(weight8 a) := df ▸ ctrl _ hf.mem
  have hg' : g∈F^(weight8 b) := dg ▸ ctrl _ hg.mem
  rcases test with ⟨rfl,room⟩|⟨hab,inold,room,cap⟩
  · apply high_preserve rows nw rfl _ (product_level hF hf' hg' room) hF ctrl
    rw [hf.monic.natDegree_mul hg.monic,df,dg]
  rw [hab] at dg hg'
  obtain ⟨f₀,g₀,ff,gg,hm⟩ := old_pair a prev inold
  let m := previous (gatePivots l) a
  have sf : SameRow V a f := ⟨hf.mem,hf.monic,df⟩
  have sg : SameRow V a g := ⟨hg.mem,hg.monic,dg⟩
  have d₁ : (f-f₀).natDegree≤m := sf.difference ff rows
  have d₂ : (g-g₀).natDegree≤m := sg.difference gg rows
  have k₁ := raised hF (wmono d₁) (ctrl _ (V.sub_mem hf.mem ff.mem))
  have k₂ := raised hF (wmono d₂) (ctrl _ (V.sub_mem hg.mem gg.mem))
  let v := f*g-f₀*g₀
  have eq : v=g*(f-f₀)+f₀*(g-g₀) := by dsimp [v];ring
  have hfd : f₀∈F^(weight8 a) := ff.degree ▸ ctrl _ ff.mem
  have vm : v∈F^(weight8 z) := eq ▸ (F^(weight8 z)).add_mem
    (product_level hF hg' k₁ room) (product_level hF hfd k₂ room)
  have vd : v.natDegree≤a+m := by
    rw [eq];exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add dg.le d₁)) (natDegree_mul_le.trans (Nat.add_le_add ff.degree.le d₂)))
  have no : v∉V := fun h => hn ((sub_add_cancel (f*g) (f₀*g₀)) ▸ V.add_mem h hm)
  have ew : augment V (f*g) = augment V v :=
    augment_eq (show f*g-v∈V by dsimp [v];rw [sub_sub_cancel];exact hm)
  have rp : rowProjection (gatePivots l) e v ∈ F^(weight8 z) := by
    apply (F^(weight8 z)).sum_mem
    intro i hi
    by_cases he : v.coeff i=0
    · simp [he]
    have di := ((le_natDegree_of_ne_zero he).trans vd)
    have eg := ctrl _ (rows.stored i hi)
    rw [rows.degree hi] at eg
    exact mul_C_mem _ (raised hF ((wmono di).trans cap) eg)
  obtain ⟨_,de,_,same,rw'⟩ := rows.new_column no
  have hkeep : reducedColumn (gatePivots l) e v ∈ F^(weight8 z) :=
    mul_C_mem _ ((F^(weight8 z)).sub_mem vm rp)
  have cz := nw.column (Finset.mem_insert_self z _)
  have ins := rw'.shape (u z) (ew ▸ cz.mem) cz.normal.ne_zero
  rw [cz.degree] at ins
  have id := (Finset.mem_insert.mp ins).resolve_right hz
  exact high_preserve rows nw (ew.trans same) (de.trans id.symm) hkeep hF ctrl

/-- Newest-first suffix with a literal local proof that every step is affordable. -/
def allowed : GateWord→GateWord→Prop
  | [],_ => True
  | (a,b,z)::s,l => allowed s l ∧ stepTest (s++l) a b z
instance (s l : GateWord) : Decidable (allowed s l) := by
  induction s with
  | nil => exact isTrue trivial
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    change Decidable (allowed s l ∧ stepTest (s++l) a b z)
    let _ := ih
    infer_instance

theorem allowed_suffix {s : GateWord} {V : Reg} (h : GateHistory (s++e8s) V)
    (ok : allowed s e8s) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  induction s generalizing V with
  | nil => exact start_cut h
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    cases h with
    | push hh hf hg df dg hn hm pay =>
      obtain ⟨t,H,mono,dd,hh',hc⟩ := ih hh ok.1
      exact ⟨t,H,mono,dd,hh',step_control (old_mem (low_aligned (by simp))) hh hf hg df dg hn pay hm.2.2.2.2.1 hc ok.2⟩
def twelveSeventhTails : Finset GateWord := {
  [(32,32,56),(32,32,64),(24,8,32),(16,8,24),(8,8,16)] /- #2 -/,
  [(32,32,56),(32,32,64),(16,16,32),(16,8,24),(8,8,16)] /- #3 -/,
  [(32,32,56),(32,32,64),(16,16,24),(16,16,32),(8,8,16)] /- #4 -/,
  [(32,32,56),(32,32,64),(16,8,24),(16,16,32),(8,8,16)] /- #5 -/,
  [(32,32,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16)] /- #6 -/,
  [(32,24,56),(32,16,48),(16,16,24),(16,16,32),(8,8,16)] /- #7 -/,
  [(32,24,56),(24,24,48),(16,16,24),(16,16,32),(8,8,16)] /- #8 -/,
  [(32,24,56),(16,16,23),(16,16,24),(16,16,32),(8,8,16)] /- #10 -/,
  [(32,24,56),(16,16,22),(16,16,24),(16,16,32),(8,8,16)] /- #11 -/,
  [(32,24,56),(16,16,21),(16,16,24),(16,16,32),(8,8,16)] /- #12 -/,
  [(32,24,56),(16,16,20),(16,16,24),(16,16,32),(8,8,16)] /- #13 -/,
  [(40,16,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16)] /- #21 -/}
def twelveSeventhWords : Finset GateWord := twelveSeventhTails.image (· ++ e8s)
theorem twelve_words_card : twelveSeventhWords.card=12 := by decide +kernel
private theorem twelve_inputs_ok : ∀ w∈twelveSeventhTails, allowed w e8s := by decide +kernel
theorem twelve_seventh_dependent {l V} (hl : l∈twelveSeventhWords) (h : GateHistory l V)
    {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨t,H,hm,hH,ha,hc⟩ := allowed_suffix h (twelve_inputs_ok _ hs)
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

theorem twelve_seventh_closure_thin : Thin (wordUnion56 twelveSeventhWords) :=
  finite_history_family_thin twelveSeventhWords fun _ hl _ hh _ hp hd => twelve_seventh_dependent hl hh hp hd

def twentyTwoWords := tenPlaneWords ∪ twelveSeventhWords
theorem twenty_two_distinct : twentyTwoWords.card=22 := by decide +kernel
theorem twenty_two_closure_thin : Thin (wordUnion56 twentyTwoWords) := by
  have he : wordUnion56 twentyTwoWords=wordUnion56 tenPlaneWords∪wordUnion56 twelveSeventhWords := by
    ext x
    simp only [twentyTwoWords,wordUnion56,Set.mem_ofPred_eq,Finset.mem_union,Set.mem_union]
    grind
  obtain ⟨f,hf,af,e⟩ := ten_plane_closure_thin
  obtain ⟨g,hg,ag,k⟩ := twelve_seventh_closure_thin
  refine ⟨fun x => f x*g x,hf.mul hg,(af.and ag).mono (fun _ h => mul_ne_zero h.1 h.2),?_⟩
  rw [he,closure_union]
  rintro x (h|h)
  · exact mul_eq_zero.mpr (Or.inl (e _ h))
  exact mul_eq_zero.mpr (Or.inr (k _ h))

theorem twenty_two_measure_zero : MeasureTheory.volume (closure (wordUnion56 twentyTwoWords))=0 :=
  twenty_two_closure_thin.null

#print axioms allowed_suffix
#print axioms twelve_words_card
#print axioms twelve_seventh_closure_thin
#print axioms twenty_two_distinct
#print axioms twenty_two_closure_thin
#print axioms twenty_two_measure_zero
end
end MF25.ChapterSix.RealHistory
end

-- SpecialSeventh9.lean
section
/-! EIGHT-FLAGS §2 exceptional history 9. The missing row 40 of W drops
the linear part of an actual difference of two 24-by-24 products. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096

def ninthBase : GateWord := [(24,24,48),(16,8,24),(8,8,16)]++e8s
def ninthMiddle : GateWord := (24,24,32)::ninthBase
def ninthWord : GateWord := (32,24,56)::ninthMiddle

private theorem special9 {F V : Reg} {f g : ℝ[X]}
    (h1 : (1:ℝ[X])∈F) (prev : GateHistory ninthBase V) (hc : Control F V)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=24) (dg : g.natDegree=24)
    (hn : f*g∉V) (hnew : Funded (augment V (f*g)) (insert 32 (gatePivots ninthBase))
      (gateSpent ninthMiddle)) : Control F (augment V (f*g)) := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  obtain ⟨w,_,nw,_,_⟩ := hnew
  obtain ⟨u,v,U,T,uv⟩ := old_pair 24 prev (by decide)
  let A := f-u
  let B := g-u
  let Cc := v-u
  let D := A+B-Cc
  let q := f*g-u*v
  have A0 : A∈V := V.sub_mem hf.mem U.mem
  have B0 : B∈V := V.sub_mem hg.mem U.mem
  have C0 : Cc∈V := V.sub_mem T.mem U.mem
  have D0 : D∈V := V.sub_mem (V.add_mem A0 B0) C0
  have prev16 : previous (gatePivots ninthBase) 24=16 := by decide
  have A1 := (show SameRow V 24 f from ⟨hf.mem,hf.monic,df⟩).difference U rows
  have B1 := (show SameRow V 24 g from ⟨hg.mem,hg.monic,dg⟩).difference U rows
  have C1 := T.difference U rows
  rw [prev16] at A1 B1 C1
  have D1 : D.natDegree≤16 := (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le A1 B1)) C1)
  have AB1 : (A*B).natDegree≤32 := natDegree_mul_le.trans (Nat.add_le_add A1 B1)
  have e1 : q=u*D+A*B := by dsimp [q,D,Cc,A,B];ring
  have up40 : q.natDegree≤40 := by
    rw [e1];exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add U.degree.le D1)) (by omega))
  have qm : q∈augment V (f*g) := (augment V (f*g)).sub_mem (new_mem _ _) (old_mem uv)
  have qnot : q∉V := fun qV=> hn ((sub_add_cancel (f*g) (u*v)) ▸ V.add_mem qV uv)
  have qne : q≠0 := fun h=>qnot (h ▸ V.zero_mem)
  have piv := nw.shape q qm qne
  have cap : ∀ j∈ insert 32 (gatePivots ninthBase), j≤40→j≤32 := by decide
  have up32 := cap _ piv up40
  have ud : (u*D).natDegree≤32 := by
    rw [show u*D=q-A*B by rw [e1,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le up32 AB1)
  have down : D.natDegree≤8 := by
    by_cases hD : D=0
    · simp [hD]
    rw [natDegree_mul U.normal.ne_zero hD,U.degree] at ud
    omega
  have us : u∈F^3 := by
    have t:=hc u U.mem
    rw [U.degree] at t
    exact t
  have ds : D∈F^1 := raised h1 (wmono down) (hc D D0)
  have as' : A∈F^2 := raised h1 (wmono A1) (hc A A0)
  have bs' : B∈F^2 := raised h1 (wmono B1) (hc B B0)
  have qs : q∈F^4 := e1 ▸ (F^4).add_mem (product_level h1 us ds (by decide)) (product_level h1 as' bs' (by decide))
  have qd : q.natDegree=32 := by
    apply Nat.le_antisymm up32
    by_contra! h
    exact qnot ((pivot_slice_stable rows nw le_sup_left h).mp qm)
  have eq : augment V (f*g)=augment V q := augment_eq (show f*g-q∈V by dsimp [q];rw [sub_sub_cancel];exact uv)
  exact high_preserve rows nw eq qd qs h1 hc

theorem ninth_control {V} (h : GateHistory ninthWord V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  cases h with
  | push mid hf hg df dg hn m pay =>
    cases mid with
    | push old Hf Hg Df Dg Hn _ Pay =>
      obtain ⟨t,H,hm,hd,ha,hc⟩ := allowed_suffix (s:=[(24,24,48),(16,8,24),(8,8,16)]) old (by decide)
      have one : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
      have h' := special9 one old hc Hf Hg Df Dg Hn Pay
      exact ⟨t,H,hm,hd,ha,step_control one (.push old Hf Hg Df Dg Hn (by assumption) Pay) hf hg df dg hn pay m.2.2.2.2.1 h' (by decide)⟩

theorem ninth_dependent {V} (h : GateHistory ninthWord V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨t,H,hm,hH,ha,hc⟩ := ninth_control h
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

#print axioms ninth_dependent
end
end MF25.ChapterSix.RealHistory
end

-- AllSeventhHistories.lean
section
/-! EIGHT-FLAGS §2 row 1 uses a genuine intermediate degree 64.
The repeated square at degree 32 and an unequal product at the last
step are compared in the original register spaces, not a truncated circuit. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
def firstBase : GateWord := [(32,32,64),(16,16,32),(8,8,16)]++e8s
def firstMiddle : GateWord := (32,32,48)::firstBase
def firstWord : GateWord := (48,16,56)::firstMiddle
private theorem sq_error {a k : ℕ} {V F : Reg} {D e} (rows : GateRows V D e)
    (h1 : (1:ℝ[X])∈F) (hc : Control F V) {f g X : ℝ[X]}
    (u : SameRow V a f) (v : SameRow V a g) (p : SameRow V a X)
    (cost : weight8 a + weight8 (previous D a) ≤ k) : f*g-X^2 ∈ F^k := by
  have d₁ := u.difference p rows
  have d₂ := v.difference p rows
  have f₁ := raised h1 (wmono d₁) (hc _ (V.sub_mem u.mem p.mem))
  have f₂ := raised h1 (wmono d₂) (hc _ (V.sub_mem v.mem p.mem))
  have g' := v.degree ▸ hc _ v.mem
  have X' := p.degree ▸ hc _ p.mem
  rw [show f*g-X^2=g*(f-X)+X*(g-X) by ring]
  exact (F^k).add_mem (product_level h1 g' f₁ cost) (product_level h1 X' f₂ cost)

private theorem degTopCancel {f g : ℝ[X]} {n : ℕ} (hn : 0<n)
    (F : f.Monic) (G : g.Monic) (df : f.natDegree=n) (dg : g.natDegree=n) :
    (f-g).natDegree<n := by
  by_cases hz : f-g=0
  · simpa [hz] using hn
  have he : f.degree=g.degree := by rw [degree_eq_natDegree F.ne_zero,degree_eq_natDegree G.ne_zero,df,dg]
  exact (natDegree_lt_natDegree hz (degree_sub_lt_left he F.ne_zero (F.trans G.symm))).trans_le df.le

private theorem inCap {V F : Reg} {m : ℕ} {x : ℝ[X]} (h1 : (1:ℝ[X])∈F)
    (hc : Control F V) (hx : x∈V) (hd : x.natDegree≤m) : x∈F^(weight8 m) :=
  raised h1 (wmono hd) (hc _ hx)

private theorem first48 {V F : Reg} (prev : GateHistory firstBase V)
    (h1 : (1:ℝ[X])∈F) (hc : Control F V) {A B f g u v Z : ℝ[X]}
    (hA : SameRow V 16 A) (hB : SameRow V 32 B)
    (U : SameRow V 32 u) (T : SameRow V 32 v) (uv : u*v∈V)
    (sf : SameRow V 32 f) (sg : SameRow V 32 g)
    (Zr : SameRow (augment V (f*g)) 48 Z) : Z-B*A∈F^5 := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  let L := (f-u)+(g-v)
  let J := (f-B)*(g-B)-(u-B)*(v-B)
  let q := f*g-u*v
  have e1 : q=B*L+J := by dsimp [q,J,L];ring
  have eq : augment V (f*g)=augment V q := augment_eq (show f*g-q∈V by dsimp [q];rw [sub_sub_cancel];exact uv)
  have old16 : previous (gatePivots firstBase) 32=16 := by decide
  have dS {x y : ℝ[X]} (hx : SameRow V 32 x) (hy : SameRow V 32 y) :
      (x-y).natDegree≤16 := old16 ▸ hx.difference hy rows
  have wS {x y : ℝ[X]} (hx : SameRow V 32 x) (hy : SameRow V 32 y) :
      x-y∈F^2 := @inCap V F 16 _ h1 hc (V.sub_mem hx.mem hy.mem) (dS hx hy)
  have dL : L.natDegree≤16 := (natDegree_add_le ..).trans (max_le (dS sf U) (dS sg T))
  have dJ : J.natDegree≤32 := (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (dS sf hB) (dS sg hB)))
    (natDegree_mul_le.trans (Nat.add_le_add (dS U hB) (dS T hB))))
  have j4 : J∈F^4 := (F^4).sub_mem (product_level h1 (wS sf hB) (wS sg hB) (by decide))
    (product_level h1 (wS U hB) (wS T hB) (by decide))
  have dQ : q.natDegree≤48 := by
    rw [e1]
    exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hB.degree.le dL)) (by omega))
  obtain ⟨P,hP,c,ez⟩ := mem_augment.mp (eq ▸ Zr.mem)
  rw [smul_eq_C_mul] at ez
  have dP : P.natDegree≤48 := by
    rw [show P=Z-C c*q by rw [←ez,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le Zr.degree.le ((natDegree_C_mul_le ..).trans dQ))
  have band32 : ∀ i∈gatePivots firstBase, i≤48→i≤32 := by decide
  have dP' : P.natDegree≤32 := by
    by_cases hz : P=0
    · simp [hz]
    exact band32 _ (rows.shape _ hP hz) dP
  let R := P + C c*J
  let S := C c*L-A
  have sV : S∈V := V.sub_mem (mul_C_mem _ (V.add_mem (V.sub_mem sf.mem U.mem) (V.sub_mem sg.mem T.mem))) hA.mem
  have dR : R.natDegree≤32 := (natDegree_add_le ..).trans (max_le dP' ((natDegree_C_mul_le ..).trans dJ))
  have r4 : R∈F^4 := (F^4).add_mem (@inCap V F 32 _ h1 hc hP dP') (mul_C_mem _ j4)
  have ea : Z-B*A=B*S+R := by rw [←ez,e1];dsimp [R,S];ring
  have ba : (B*A).natDegree=48 := by rw [hB.normal.natDegree_mul hA.normal,hB.degree,hA.degree]
  have dz := degTopCancel (by decide) Zr.normal (hB.normal.mul hA.normal) Zr.degree ba
  have ds : (B*S).natDegree≤47 := by
    rw [show B*S=(Z-B*A)-R by rw [ea,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))
  have ds' : S.natDegree≤8 := by
    by_cases h0 : S=0
    · simp [h0]
    rw [natDegree_mul hB.normal.ne_zero h0,hB.degree] at ds
    have band8 : ∀ i∈gatePivots firstBase, i<16→i≤8 := by decide
    exact band8 _ (rows.shape _ sV h0) (by omega)
  rw [ea]
  exact (F^5).add_mem (product_level h1 (@inCap V F 32 _ h1 hc hB.mem hB.degree.le)
    (@inCap V F 8 _ h1 hc sV ds') (by decide)) (raised h1 (by decide : 4≤5) r4)

private theorem firstLast {F V : Reg} (hh : GateHistory firstBase V) (h1 : (1:ℝ[X])∈F) (hc : Control F V)
    {f g P G : ℝ[X]} (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=32) (dg : g.natDegree=32)
    (hmid : GateHistory firstMiddle (augment V (f*g))) (hm : Control F (augment V (f*g)))
    (hP : GateInput (augment V (f*g)) P) (hG : GateInput (augment V (f*g)) G)
    (dp : P.natDegree=48) (dG : G.natDegree=16) (hn : P*G∉augment V (f*g))
    (pay : Funded (augment (augment V (f*g)) (P*G)) (insert 56 (gatePivots firstMiddle)) (gateSpent firstWord)) :
    Control F (augment (augment V (f*g)) (P*G)) := by
  let W := augment V (f*g)
  obtain ⟨e,_,old,_,_⟩ := hh.funded
  obtain ⟨b,_,mid,_,_⟩ := hmid.funded
  obtain ⟨w,_,nw,_,_⟩ := pay
  let A := e 16
  have hA : SameRow V 16 A := old.column (by decide)
  obtain ⟨u,v,U,T,holdB⟩ := old_pair 16 hh (by decide)
  let B := u*v
  have hB : SameRow V 32 B := ⟨holdB,U.normal.mul T.normal,U.product_degree T⟩
  obtain ⟨z,y,Z,Y,holdC⟩ := old_pair 32 hh (by decide)
  let Cc := z*y
  have hC : SameRow V 64 Cc := ⟨holdC,Z.normal.mul Y.normal,Z.product_degree Y⟩
  have b3 : B-A^2∈F^3 := sq_error old h1 hc U T hA (by decide)
  have c6 : Cc-B^2∈F^6 := sq_error old h1 hc Z Y hB (by decide)
  have h48 : SameRow W 48 P := ⟨hP.mem,hP.monic,dp⟩
  have Z5 := first48 hh h1 hc hA hB Z Y holdC ⟨hf.mem,hf.monic,df⟩ ⟨hg.mem,hg.monic,dg⟩ h48
  have h16 : SameRow W 16 G := ⟨hG.mem,hG.monic,dG⟩
  have am : SameRow W 16 A := ⟨old_mem hA.mem,hA.normal,hA.degree⟩
  have subA := h16.difference am mid
  have pp : previous (gatePivots firstMiddle) 16=8 := by decide
  rw [pp] at subA
  have p6 : P∈F^6 := @inCap W F 48 _ h1 hm hP.mem dp.le
  have a2 : A∈F^2 := @inCap V F 16 _ h1 hc hA.mem hA.degree.le
  have b4 : B∈F^4 := @inCap V F 32 _ h1 hc hB.mem hB.degree.le
  have ga1 : G-A∈F^1 := @inCap W F 8 _ h1 hm (W.sub_mem hG.mem am.mem) subA
  let q := P*G-Cc
  have q7 : q∈F^7 := by
    rw [show q=P*(G-A)+(P-B*A)*A-B*(B-A^2)-(Cc-B^2) by dsimp [q];ring]
    exact (F^7).sub_mem ((F^7).sub_mem ((F^7).add_mem (product_level h1 p6 ga1 (by decide))
      (product_level h1 Z5 a2 (by decide))) (product_level h1 b4 b3 (by decide))) (raised h1 (by decide : 6≤7) c6)
  have notW : q∉W := fun h=>hn ((sub_add_cancel (P*G) Cc) ▸ W.add_mem h (old_mem holdC))
  have qne : q≠0 := fun h=>notW (h ▸ W.zero_mem)
  have qin : q∈augment W (P*G) := (augment W (P*G)).sub_mem (new_mem _ _) (old_mem (old_mem holdC))
  have qsmall := degTopCancel (by decide) (hP.monic.mul hG.monic) hC.normal
    (show (P*G).natDegree=64 by rw [hP.monic.natDegree_mul hG.monic,dp,dG]) hC.degree
  have qd : q.natDegree=56 := by
    have bd : ∀ j∈insert 56 (gatePivots firstMiddle),j<64→j≤56 := by decide
    apply Nat.le_antisymm (bd _ (nw.shape _ qin qne) qsmall)
    by_contra! hh'
    exact notW ((pivot_slice_stable mid nw le_sup_left hh').mp qin)
  have eq : augment W (P*G)=augment W q := augment_eq (show P*G-q∈W by dsimp [q];rw [sub_sub_cancel];exact old_mem holdC)
  exact high_preserve mid nw eq qd q7 h1 hm

theorem first_control {V} (h : GateHistory firstWord V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  cases h with
  | push mid hf hg df dg hn _ pay =>
    cases mid with
    | push old Hf Hg Df Dg Hn hm Pay =>
      obtain ⟨t,H,mono,hd,ha,hc⟩ := allowed_suffix (s:=[(32,32,64),(16,16,32),(8,8,16)]) old (by decide)
      have one : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
      have h' := step_control one old Hf Hg Df Dg Hn Pay hm.2.2.2.2.1 hc (by decide)
      exact ⟨t,H,mono,hd,ha,firstLast old one hc Hf Hg Df Dg (.push old Hf Hg Df Dg Hn hm Pay) h' hf hg df dg hn pay⟩

theorem first_dependent {V} (h : GateHistory firstWord V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨t,H,hm,hH,ha,hc⟩ := first_control h
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

def allSeventhWords := insert firstWord (insert ninthWord twelveSeventhWords)
theorem fourteen_distinct : allSeventhWords.card=14 := by decide +kernel
theorem fourteen_dependent {l V} (hl : l∈allSeventhWords) (h : GateHistory l V)
    {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  rcases Finset.mem_insert.mp hl with rfl | rest
  · exact first_dependent h hp hd
  rcases Finset.mem_insert.mp rest with rfl | more
  · exact ninth_dependent h hp hd
  exact twelve_seventh_dependent more h hp hd
theorem all_seventh_closure_thin : Thin (wordUnion56 allSeventhWords) :=
  finite_history_family_thin allSeventhWords fun _ hl _ hh _ hp hd => fourteen_dependent hl hh hp hd

def twentyFourWords := tenPlaneWords ∪ allSeventhWords
theorem twenty_four_distinct : twentyFourWords.card=24 := by decide +kernel
theorem joint_word_thin {A B : Finset GateWord} (hA : Thin (wordUnion56 A)) (hB : Thin (wordUnion56 B)) : Thin (wordUnion56 (A∪B)) := by
  have he : wordUnion56 (A ∪ B)=wordUnion56 A∪wordUnion56 B := by
    ext x
    simp only [wordUnion56,Set.mem_ofPred_eq,Finset.mem_union,Set.mem_union]
    grind
  obtain ⟨f,hf,af,e⟩ := hA
  obtain ⟨g,hg,ag,k⟩ := hB
  refine ⟨fun x => f x*g x,hf.mul hg,(af.and ag).mono (fun _ h => mul_ne_zero h.1 h.2),?_⟩
  rw [he,closure_union]
  rintro x (h|h)
  · exact mul_eq_zero.mpr (Or.inl (e _ h))
  exact mul_eq_zero.mpr (Or.inr (k _ h))

theorem twenty_four_closure_thin : Thin (wordUnion56 twentyFourWords) := joint_word_thin ten_plane_closure_thin all_seventh_closure_thin
theorem twenty_four_measure_zero : MeasureTheory.volume (closure (wordUnion56 twentyFourWords))=0 :=
  twenty_four_closure_thin.null
theorem twenty_four_empty_interior : interior (closure (wordUnion56 twentyFourWords))=∅ :=
  twenty_four_closure_thin.empty

#print axioms first_dependent
#print axioms fourteen_distinct
#print axioms all_seventh_closure_thin
#print axioms twenty_four_distinct
#print axioms twenty_four_closure_thin
#print axioms twenty_four_measure_zero
#print axioms twenty_four_empty_interior
end
end MF25.ChapterSix.RealHistory
end
