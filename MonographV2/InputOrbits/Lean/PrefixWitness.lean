import ExampleOrbits
import Mathlib.Algebra.CubicDiscriminant

/-! Supplementary pointwise calculation for Section 10.5.1.
The degree-table argument already gives a uniform open miss. Here the
open set is required to contain the literal point Z=1 in (A4). -/
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Set Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1300000

def prefixCubic (θ : Parameters) : Cubic ℝ :=
  ⟨20,-15*θ.u,-6*θ.v,-θ.w⟩

theorem prefixCubic_eval (θ : Parameters) (x : ℝ) :
    (prefixCubic θ).toPoly.eval x = sexticCubic θ x := by
  simp [prefixCubic,Cubic.toPoly,sexticCubic]
  ring

theorem prefixCubic_discriminant (θ : Parameters) :
    (prefixCubic θ).discr = 2160*(8*(depressedA θ)^3-5*(depressedB θ)^2) := by
  unfold prefixCubic Cubic.discr depressedA depressedB
  simp only
  ring

theorem fixed_menu_requires_split {Θ : Set Parameters} (h : hasDense Θ 2 24) :
    ∃ θ ∈ Θ, ThreeRoots (sexticCubic θ) := by
  apply (affine_dense_iff_three Θ).mp
  apply Set.Subset.trans h
  apply closure_mono
  rintro _ ⟨p,d,nz,r,rfl⟩
  exact ⟨p,d,nz,⟨1,mem_univ _,one_ne_zero,0,by simpa using r⟩,rfl⟩

def witnessOne24 : ℝ[X] := (X^12 + C 2*X^11)^2 - C 2*X^11

theorem witness_one_gate :
    ∃ ε>0,
    ∀ (Y W : ℝ[X]), RootAtInfinity 12 Y W →
    Y.natDegree=24 → Y.Monic →
    1 < W.coeff 11 → 1 < (W^2-Y).coeff 11 →
    (∀ i : ℕ, 3 ≤ i → i ≤ 10 → abs (W.coeff i) < ε ∧ abs ((W^2-Y).coeff i) < ε) →
    ∀ (θ : Parameters) (a q : ℝ), a≠0 →
    runs θ 2 (linearAffine a (q+a*θ.u/4) Y) →
    0<8*(depressedA θ)^3-5*(depressedB θ)^2 := by
  obtain ⟨ε,hε,hu⟩ := gate_exclusion_uniform
  refine ⟨ε/512,by positivity,?_⟩
  intro Y W root dy my hW hR hs θ a q ha hrun
  have rp : 0 < (W^2-Y).coeff 11 := by linarith
  have hr := (runs_transformed_iff ha).mpr hrun
  obtain ⟨t,ht,hF,hG⟩ := normalize24_necessity root dy my (transformed θ a q) rp.ne' hr
  let H := H24 Y W t
  let z := armZ H
  have hz : 1+t < 2*z := by
    have h := mul_lt_mul_of_pos_left hR ht
    change _<2*armZ (H24 Y W t)
    rw [H24_Z]
    nlinarith
  have hz1 : 1 ≤ 2*z := by linarith
  have hzpos : 0<z := by linarith
  have rows (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 10) : |normRows H i|<ε := by
    obtain ⟨hw,hr⟩ := hs i hi hj
    have hc : |H.coeff i|<ε/512*(1+t) := by
      change |(H24 Y W t).coeff i|<_
      rw [H24,coeff_add,coeff_C_mul]
      calc
        _ ≤ |W.coeff i|+|t*(W^2-Y).coeff i| := abs_add_le ..
        _ = |W.coeff i|+t*|(W^2-Y).coeff i| := by rw [abs_mul,abs_of_pos ht]
        _ < _ := by nlinarith [mul_lt_mul_of_pos_left hr ht]
    have hp : 1+t ≤ 512 * z^(12-i) := by
      have hle : 1 ≤ 12-i := by omega
      calc
        1+t ≤ 2*z := hz.le
        _ ≤ (2*z)^(12-i) := by simpa only [pow_one] using pow_le_pow_right₀ hz1 hle
        _ = (2:ℝ)^(12-i) * z^(12-i) := mul_pow ..
        _ ≤ (2:ℝ)^9 * z^(12-i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
            (by omega : 12-i ≤ 9)) (pow_nonneg hzpos.le _)
        _ = 512 * z^(12-i) := by norm_num
    rw [normRows,abs_div,abs_of_pos (pow_pos hzpos _),div_lt_iff₀ (pow_pos hzpos _)]
    apply hc.trans_le
    change ε / 512 * (1+t) ≤ ε * z^(12-i)
    calc
      _ ≤ ε / 512 * (512 * z^(12-i)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨hm,hd⟩ := H24_head root t
  obtain ⟨_,hpos⟩ := hu H hd hm hzpos rows θ a q hF hG
  have ap : 0<a^6 := by rw [show 6=3*2 by decide,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ ha)
  exact (mul_pos_iff.mp hpos).resolve_right (fun h => (not_lt_of_ge ap.le) h.1) |>.2

theorem open_witness_one :
    ∃ U : Set (VectorAt 24), IsOpen U ∧ vector 24 witnessOne24 ∈ U ∧ U ⊆ domain 24 ∧
      ∀ (Θ : Set Parameters) (S : Set ℝ) (x : VectorAt 24), x ∈ U →
      x ∈ movedImage Θ S 2 24 →
      ∃ θ ∈ Θ, 0 < 8*(depressedA θ)^3-5*(depressedB θ)^2 := by
  obtain ⟨ε,hε,hu⟩ := witness_one_gate
  let c : ℝ := 2
  have hc : 0<c := by dsimp [c];linarith
  let W0 : ℝ[X] := X^12+C c*X^11
  let R0 : ℝ[X] := C c*X^11
  let Y0 := W0^2-R0
  have dr : R0.natDegree=11 := by change (C c*X^11).natDegree=11; rw [natDegree_C_mul hc.ne',natDegree_X_pow]
  have dw : W0.natDegree=12 := by
    change (X^12+R0).natDegree=_
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [dr,natDegree_X_pow];decide),natDegree_X_pow]
  have mw : W0.Monic := (monic_X_pow 12).add_of_left (degree_lt_degree (by rw [dr,natDegree_X_pow];decide))
  have dws : (W0^2).natDegree=24 := by rw [natDegree_pow,dw]
  have drw : R0.natDegree<(W0^2).natDegree := by rw [dr,dws];decide
  have dy : Y0.natDegree=24 := (natDegree_sub_eq_left_of_natDegree_lt drw).trans dws
  have my : Y0.Monic := (mw.pow 2).sub_of_left (degree_lt_degree drw)
  have eR : W0^2-Y0=R0 := by dsimp [Y0];ring
  have root0 : RootAtInfinity 12 Y0 W0 := ⟨mw,dw,by rw [eR,dr];decide⟩
  have top : Y0.coeff 24 = 1 := by rw [←dy,my.coeff_natDegree]
  let x0 : domain 24 := ⟨vector 24 Y0,show Y0.coeff 24 ≠ 0 by rw [top];norm_num⟩
  have h0 : normalizedTarget x0 = Y0 := by
    have he : leading x0 = 1 := top
    rw [normalizedTarget,he,inv_one,map_one,one_mul]
    ext i
    by_cases hi : i < 25
    · exact polynomial_coeff x0.val ⟨i,hi⟩
    have low := (polynomial_degree x0.property).1
    rw [coeff_eq_zero_of_natDegree_lt (show (polynomial x0.val).natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show Y0.natDegree < i by omega)]
  obtain ⟨W,cW,hW⟩ := continuous_root (s:=12) (by decide) (normalized_continuous 24)
    (fun x=>(normalized_spec x (by decide)).1)
    (fun x=>(normalized_spec x (by decide)).2)
  have wx0 : W x0=W0 := (hW x0).unique (h0.symm ▸ root0)
  let R := fun x : domain 24 => (W x)^2-normalizedTarget x
  have cR : RowContinuous R := cW.square.sub (normalized_continuous 24)
  let T : Set (domain 24) :=
    {x | 1<(W x).coeff 11} ∩ {x | 1<(R x).coeff 11} ∩
      ⋂ i : Fin 8, {x | |(W x).coeff (i.val+3)|<ε} ∩ {x | |(R x).coeff (i.val+3)|<ε}
  have op : IsOpen T := by
    unfold T
    apply IsOpen.inter
    · exact (isOpen_lt continuous_const (cW 11)).inter (isOpen_lt continuous_const (cR 11))
    · apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_lt ((cW _).abs) continuous_const).inter (isOpen_lt ((cR _).abs) continuous_const)
  have rx0 : R x0=R0 := by unfold R;rw [wx0,h0,eR]
  have ht0 : x0∈T := by
    simp only [T,mem_inter_iff,mem_ofPred_eq,mem_iInter,wx0,rx0]
    have e11 : 1<c := by dsimp [c];linarith
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [W0,coeff_add,coeff_X_pow,coeff_C_mul] using e11
    · simpa [R0,coeff_C_mul,coeff_X_pow] using e11
    · intro i
      have hi11 : i.val+3≠11 := by omega
      have hi12 : i.val+3≠12 := by omega
      simp [W0,R0,coeff_C_mul,coeff_X_pow,hi11,hi12,hε]
  refine ⟨Subtype.val '' T,(domain_open 24).isOpenMap_subtypeVal _ op,⟨x0,ht0,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩;exact x.property
  intro Θ S v hv hm
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨P,dp,_,⟨a,_,hane,b,θ,hθ,V,pr,hp⟩,hv⟩ := hm
  have ep : polynomial x.val=P := by
    ext i
    by_cases hi : i < 25
    · rw [polynomial_coeff x.val ⟨i,hi⟩,←hv];rfl
    · have hd := (polynomial_degree x.property).1
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (polynomial x.val).natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
  let q := b-a*θ.u/4
  have eqb : q+a*θ.u/4=b := by unfold q;ring
  have hr : runs θ 2 (linearAffine a (q+a*θ.u/4) (normalizedTarget x)) := by
    refine ⟨V,pr,?_⟩
    rw [eqb,normalizedTarget,ep]
    change (C (leading x)⁻¹*P).comp (C a*X+C b)∈V
    rw [mul_comp,C_comp]
    exact mul_C_mem (leading x)⁻¹ hp
  have hx' : 1<(W x).coeff 11 ∧ 1<(R x).coeff 11 ∧
      ∀ i : Fin 8, |(W x).coeff (i.val+3)|<ε ∧ |(R x).coeff (i.val+3)|<ε := by
    simpa only [T,mem_inter_iff,mem_ofPred_eq,mem_iInter,and_assoc] using hx
  have hs (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 10) :
      |(W x).coeff i|<ε ∧ |(R x).coeff i|<ε := by
    have h := hx'.2.2 ⟨i-3,by omega⟩
    simpa [Nat.sub_add_cancel hi] using h
  have dpos := hu (normalizedTarget x) (W x) (hW x)
    (normalized_spec x (by decide)).2 (normalized_spec x (by decide)).1
    hx'.1 hx'.2.1 hs θ a q hane hr
  exact ⟨θ,hθ,dpos⟩

theorem witness_one_misses {Θ : Set Parameters}
    (h : ¬ ∃ θ ∈ Θ, ThreeRoots (sexticCubic θ)) :
    vector 24 witnessOne24 ∈ domain 24 ∧
    vector 24 witnessOne24 ∉ closure (movedImage Θ univ 2 24) := by
  obtain ⟨U,op,mem,sub,gate⟩ := open_witness_one
  refine ⟨sub mem,?_⟩
  intro hc
  obtain ⟨v,hv,hv'⟩ := (mem_closure_iff.mp hc) U op mem
  obtain ⟨θ,m,s⟩ := gate Θ univ v hv hv'
  exact h ⟨θ,m,(three_distinct_iff_disc θ).mpr s⟩

#print axioms prefixCubic_eval
#print axioms prefixCubic_discriminant
#print axioms fixed_menu_requires_split
#print axioms open_witness_one
#print axioms witness_one_misses
end
end StructureCompetition.PrefixFamilies
