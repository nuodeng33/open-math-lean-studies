import AffinePrefixUniformMiss
import AffinePrefixAffineDense24
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection Set Filter Topology
open scoped Polynomial
noncomputable section
theorem open_parameter_gate24 (K : ℝ) (hK : 0 ≤ K) :
    ∃ U : Set (VectorAt 24), IsOpen U ∧ U.Nonempty ∧ U ⊆ domain 24 ∧
      ∀ (Θ : Set Parameters) (S : Set ℝ) (x : VectorAt 24), x ∈ U →
      x ∈ movedImage Θ S 2 24 →
      ∃ θ ∈ Θ, ∃ a ∈ S, 0 < 8*(depressedA θ)^3-5*(depressedB θ)^2 ∧
        (K+1)^2 < a^2*depressedA θ := by
  obtain ⟨ε,hε,hu⟩ := all_parameter_miss24
  let c := 4*(K+1)+1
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
  obtain ⟨x0,h0⟩ := ordinary_point dy my
  obtain ⟨W,cW,hW⟩ := continuous_root (s:=12) (by decide) (normalized_continuous 24)
    (fun x=>(normalized_spec x (by decide)).1)
    (fun x=>(normalized_spec x (by decide)).2)
  have wx0 : W x0=W0 := (hW x0).unique (h0.symm ▸ root0)
  let R := fun x : domain 24 => (W x)^2-normalizedTarget x
  have cR : RowContinuous R := cW.square.sub (normalized_continuous 24)
  let T : Set (domain 24) :=
    {x | 4*(K+1)<(W x).coeff 11} ∩ {x | 4*(K+1)<(R x).coeff 11} ∩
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
    have e11 : 4*(K+1)<c := by dsimp [c];linarith
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [W0,coeff_add,coeff_X_pow,coeff_C_mul] using e11
    · simpa [R0,coeff_C_mul,coeff_X_pow] using e11
    · intro i
      have hi11 : i.val+3≠11 := by omega
      have hi12 : i.val+3≠12 := by omega
      simp [W0,R0,coeff_C_mul,coeff_X_pow,hi11,hi12,hε]
  refine ⟨Subtype.val '' T,(domain_open 24).isOpenMap_subtypeVal _ op,⟨x0.val,x0,ht0,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩;exact x.property
  intro Θ S v hv hm
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨P,dp,_,⟨a,ha,hane,b,θ,hθ,V,pr,hp⟩,hv⟩ := hm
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
  have hx' : 4*(K+1)<(W x).coeff 11 ∧ 4*(K+1)<(R x).coeff 11 ∧
      ∀ i : Fin 8, |(W x).coeff (i.val+3)|<ε ∧ |(R x).coeff (i.val+3)|<ε := by
    simpa only [T,mem_inter_iff,mem_ofPred_eq,mem_iInter,and_assoc] using hx
  have hs (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 10) :
      |(W x).coeff i|<ε ∧ |(R x).coeff i|<ε := by
    have h := hx'.2.2 ⟨i-3,by omega⟩
    simpa [Nat.sub_add_cancel hi] using h
  obtain ⟨dpos,big⟩ := hu K hK (normalizedTarget x) (W x) (hW x)
    (normalized_spec x (by decide)).2 (normalized_spec x (by decide)).1
    hx'.1 hx'.2.1 hs θ a q hane hr
  exact ⟨θ,hθ,a,ha,dpos,big⟩
theorem nonpositive_affine_not_dense24 {Θ : Set Parameters}
    (hΘ : ∀ θ∈Θ, 8*(depressedA θ)^3-5*(depressedB θ)^2≤0) :
    ¬ domain 24 ⊆ closure (movedImage Θ univ 2 24) := by
  obtain ⟨U,op,⟨x,hx⟩,sub,h⟩ := open_parameter_gate24 0 (by norm_num)
  intro hd
  obtain ⟨y,hy,hm⟩ := (mem_closure_iff.mp (hd (sub hx))) U op hx
  obtain ⟨θ,hθ,_,_,hh,_⟩ := h Θ univ y hy hm
  exact (not_lt_of_ge (hΘ θ hθ)) hh
theorem bounded_translate_not_dense24 {Θ : Set Parameters} {K : ℝ}
    (hK : 0 ≤ K) (hΘ : ∀ θ∈Θ, depressedA θ≤K) :
    ¬ domain 24 ⊆ closure (movedImage Θ {1} 2 24) := by
  obtain ⟨U,op,⟨x,hx⟩,sub,h⟩ := open_parameter_gate24 K hK
  intro hd
  obtain ⟨y,hy,hm⟩ := (mem_closure_iff.mp (hd (sub hx))) U op hx
  obtain ⟨θ,hθ,a,ha,_,hb⟩ := h Θ {1} y hy hm
  have e : a=1 := ha
  rw [e,one_pow,one_mul] at hb
  nlinarith [hΘ θ hθ]
#print axioms open_parameter_gate24
#print axioms nonpositive_affine_not_dense24
#print axioms bounded_translate_not_dense24
end
end StructureCompetition.PrefixFamilies
