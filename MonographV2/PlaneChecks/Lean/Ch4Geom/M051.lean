module
public import Ch4Geom.M050
public import Ch4Geom.M028
public import Ch4Geom.M031

-- Source DropUnion.CActualTerminalRepresentation
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

def cProjectorFifthPoly (P:Mat33) : ℝ[X] :=
  (vecPoly32 (acCanonicalBasis .product24 P 6)).comp (X+C (acProjectorCenter .product24 P))
def cProjectorLastPoly (P:Mat33) : ℝ[X] :=
  (vecPoly32 (acCanonicalBasis .product24 P 7)).comp (X+C (acProjectorCenter .product24 P))

def cTermW (u:Fin 25→ℝ) : ℝ[X] :=
  eplusPoly (bCenteredH4 u+u 19) (bCenteredH2 u+u 18-6*u 19*bCenter u^2)
    (bCenteredH1 u+u 17+2*u 18*bCenter u-8*u 19*bCenter u^3)

lemma cTermW_mem (u:Fin 25→ℝ) : cTermW u∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩

lemma cTermW_shift (u:Fin 25→ℝ) :
    (normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)).comp (X+C (bCenter u)) =
      H_drop (bCenteredPrefix u)+cTermW u+
      C (bCenteredH0 u+u 17*bCenter u+u 18*bCenter u^2-3*u 19*bCenter u^4) := by
  have sum (H:ℝ[X]) (a b c h4 h2 h1 h0 d:ℝ) :
      H+C h4*Q_poly+C h2*S_poly+C h1*X+C h0+
        (C a*(X+C d)+C b*((X+C d)*(X+C d))+
          C c*(Q_poly-C (6*d^2)*S_poly-C (8*d^3)*X-C (3*d^4))) =
      H+eplusPoly (h4+c) (h2+b-6*c*d^2) (h1+a+2*b*d-8*c*d^3)+
        C (h0+a*d+b*d^2-3*c*d^4) := by
    unfold eplusPoly S_poly
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have h : normH .product24 u=nb u 4 := bNorm_common_poly .product24 u 4 (by decide)
  have q : normQ .product24 u=nb u 3 := bNorm_common_poly .product24 u 3 (by decide)
  have x : normX .product24 u=X := by
    exact (bNorm_common_poly .product24 u 1 (by decide)).trans rfl
  have s : normS .product24 u=X*X := by
    exact (bNorm_common_poly .product24 u 2 (by decide)).trans rfl
  unfold normLower3
  rw [h,q,x,s]
  simp only [add_comp,mul_comp,C_comp,X_comp]
  rw [bCenter_octic,bCenter_quartic]
  exact sum (H_drop (bCenteredPrefix u)) (u 17) (u 18) (u 19)
    (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u) (bCenteredH0 u) (bCenter u)

lemma cProjectorFifth_diff_raw (u:Fin 25→ℝ) :
    (normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-
      cProjectorFifthPoly (normProj25 .product24 u)∈V_sub (bCenteredPrefix u) := by
  have hc:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hm : bShiftLin (bCenter u) (normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 6)) ∈
      Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6) :=
        Submodule.mem_map_of_mem (cFifth_canonical_lower_diff u)
  rw [bCenter_prefix_span] at hm
  change ((normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 6)).comp
    (X+C (bCenter u)))∈V_sub (bCenteredPrefix u) at hm
  rw [sub_comp] at hm
  unfold cProjectorFifthPoly
  rw [hc]
  exact hm

lemma cShiftOld_span_le (u:Fin 25→ℝ) :
    Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product24 u 7) ≤
      V_sub (bCenteredPrefix u) ⊔ Submodule.span ℝ ({cProjectorFifthPoly (normProj25 .product24 u)}:Set ℝ[X]) := by
  rw [normPrefixSpan,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  by_cases hi6:i.val<6
  · apply Submodule.mem_sup_left
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .product24 u]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,hi6,rfl⟩)
  have h6:i=6 := Fin.ext (by omega)
  subst i
  have hdiff:=cProjectorFifth_diff_raw u
  have hP:cProjectorFifthPoly (normProj25 .product24 u)∈
      V_sub (bCenteredPrefix u) ⊔ Submodule.span ℝ ({cProjectorFifthPoly (normProj25 .product24 u)}:Set ℝ[X]) :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hh:=Submodule.add_mem _ (Submodule.mem_sup_left hdiff) hP
  rw [sub_add_cancel] at hh
  exact hh

lemma cLow12_mem (u:Fin 25→ℝ) (v:Fin 5→ℝ) : cLow12 u v∈normPrefixPoly6 .product24 u := by
  unfold cLow12
  rw [←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (normLower3_mem .product24 u (v 0) (v 1) (v 2))
    (Submodule.smul_mem _ _ (np_mem .product24 u 4 (by decide))))
    (Submodule.smul_mem _ _ (np_mem .product24 u 5 (by decide)))

/-- The actual bounded canonical fifth polynomial is used even as original raw
fifth factors diverge. The last readout translation is exactly a free V-shift. -/
theorem cActualTerminal_repr (u:Fin 25→ℝ) :
    let p:=bCenteredPrefix u
    let P:=cProjectorFifthPoly (normProj25 .product24 u)
    let Z:=cProjectorLastPoly (normProj25 .product24 u)
    ∃ v∈VPlus_sub p, Z-cTerminal p P v (cTermW u)∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
  intro p P Z
  let a:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let rawP:=normPolyBasis25 .product24 u 6
  let U:=V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X])
  let L:=rawP.comp (X+C (bCenter u))+(cLow12 u a).comp (X+C (bCenter u))-P
  have hlow:(cLow12 u a).comp (X+C (bCenter u))∈V_sub p := by
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .product24 u]
    exact Submodule.mem_map_of_mem (cLow12_mem u a)
  have hL:L∈V_sub p := by
    unfold L
    have hdiff:=cProjectorFifth_diff_raw u
    have reorder (a b p : ℝ[X]) : a+b-p=a-p+b := by abel
    rw [reorder]
    exact Submodule.add_mem _ hdiff hlow
  let v:=L-C (L.coeff 0)
  have hv:v∈VPlus_sub p := aV_split_constant _ hL
  let c:=bCenteredH0 u+u 17*bCenter u+u 18*bCenter u^2-3*u 19*bCenter u^4
  let w:=cTermW u
  have heq : (normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))=
      (P+L)*(H_drop p+w+C c) := by
    have hform:normPolyBasis25 .product24 u 7=(rawP+cLow12 u a)*(normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)) := by
      exact normLast_high .product24 u (by decide)
    rw [hform]
    rw [mul_comp,add_comp,cTermW_shift]
    have expand (p a b : ℝ[X]) : p+(a+b-p)=a+b := by abel
    unfold L
    rw [expand]
  have hpU:P∈U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hLUV:L∈U := Submodule.mem_sup_left hL
  have hH: H_drop p+w∈V_sub p := Submodule.add_mem _ (Submodule.subset_span ⟨4,rfl⟩)
    (aEPlus_le_V _ (cTermW_mem u))
  have hRaw:(normPolyBasis25 .product24 u 7).comp (X+C (bCenter u))-cTerminal p P v w∈U := by
    rw [heq,cTerminal]
    have he:(P+L)*(H_drop p+w+C c)-(P+v)*(H_drop p+w)=
        C c*(P+L)+C (L.coeff 0)*(H_drop p+w) := by
      have expand (a b t e f : ℝ[X]) :
          (a+b)*(t+e)-(a+(b-f))*t=e*(a+b)+f*t := by ring
      exact expand P L (H_drop p+w) (C c) (C (L.coeff 0))
    rw [he,←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hpU hLUV))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left hH))
  have hc:=acProjectorCenter_cross .product24 _ u
    (acCanonical_cross_lower_diff .product24 .product24 u (actual_norm_pivot_det .product24 u))
  have hCanon:=cShiftOld_span_le u (Submodule.mem_map_of_mem (actual_last_canonical_div .product24 u))
  change ((normPolyBasis25 .product24 u 7-vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp
    (X+C (bCenter u)))∈U at hCanon
  rw [sub_comp] at hCanon
  have hcZ:Z=(vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 7)).comp (X+C (bCenter u)) := by
    unfold Z cProjectorLastPoly;rw [hc]
  refine ⟨v,hv,?_⟩
  rw [hcZ]
  have hh:=Submodule.sub_mem _ hRaw hCanon
  have expand (a b d : ℝ[X]) : (a-b)-(a-d)=d-b := by abel
  rw [expand] at hh
  exact hh

#print axioms cActualTerminal_repr
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
