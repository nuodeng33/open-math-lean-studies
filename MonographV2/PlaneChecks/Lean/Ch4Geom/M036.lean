module
public import Ch4Geom.M001
public import Ch4Geom.M016
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.NormNum
public import Ch4Geom.M033

-- Source BShiftedCenteredIncidence
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- The original normalized polynomial output with exactly 33 parameters:
one free center, 24 genuinely centered gate coordinates, eight readouts. -/
def bShiftedCenteredGate {R:Type*} [Zero R] (w:Fin 33→R) : Fin 25→R :=
  Fin.cons 0 (fun j:Fin 24=>w (Fin.castAdd 8 j.succ))

def bShiftedCenteredOutput {R:Type*} [CommRing R] (w:Fin 33→R) : R[X] :=
  ∑ j:Fin 8,C (normReadPart33 w j)*
    (normBasis25R .product20 (bShiftedCenteredGate w) j).comp (X+C (-w 0))

theorem bShiftedCenteredGate_map {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (w:Fin 33→R):
    f ∘ bShiftedCenteredGate w=bShiftedCenteredGate (f ∘ w) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [bShiftedCenteredGate,Function.comp_apply]
  · simp [bShiftedCenteredGate,Function.comp_apply]

theorem bShiftedCenteredOutput_map {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (w:Fin 33→R):
    (bShiftedCenteredOutput w).map f=bShiftedCenteredOutput (f ∘ w) := by
  unfold bShiftedCenteredOutput
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_comp,normBasis25R_map,
    bShiftedCenteredGate_map,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg]
  rfl

def bShiftedCenteredEval (k:Fin 33):MvPolynomial (Fin 33) ℚ :=
  (bShiftedCenteredOutput MvPolynomial.X).coeff k.val

theorem bShiftedCenteredEval_exact (w:Fin 33→ℝ) (k:Fin 33):
    MvPolynomial.aeval w (bShiftedCenteredEval k)=(bShiftedCenteredOutput w).coeff k.val := by
  let f: MvPolynomial (Fin 33) ℚ→+*ℝ := (MvPolynomial.aeval w).toRingHom
  change f ((bShiftedCenteredOutput MvPolynomial.X).coeff k.val)=_
  rw [←Polynomial.coeff_map,bShiftedCenteredOutput_map]
  have he:f ∘ (MvPolynomial.X : Fin 33→MvPolynomial (Fin 33) ℚ)=w:=
    funext (fun i=>MvPolynomial.aeval_X w i)
  rw [he]

/-- Centering may destroy algebraic independence of the apparent 25-vector
because slot zero becomes zero.  The actual free center plus remaining
24 normalized slots and eight readouts still has independent parameters. -/
theorem bShiftedCenteredTail_independent (t:ℝ) (n:Fin 25→ℝ) (h0:n 0=0)
    {p:E32} (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (affineSpaceProj (-t) (normProj25 .product20 n)) p=p) :
    AlgebraicIndependent ℚ (fun j:Fin 24=>n j.succ) := by
  have hGr:(normProj25 .product20 n)∈Gr8:=(normProj25_frame_fixes .product20 n).1
  have hm:p∈subspaceOfProj (affineSpaceProj (-t) (normProj25 .product20 n)):=by
    rw [mem_subspaceOfProj_iff]
    exact hfix
  rw [affineSpaceProj_subspace (-t) hGr,normProj25_subspace] at hm
  obtain ⟨p0,hp0,hpe⟩:=Submodule.mem_map.mp hm
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hp0
  let w:Fin 33→ℝ:=Fin.append (Fin.cons t (fun j:Fin 24=>n j.succ)) c
  have hw0:w 0=t:=rfl
  have hwg:bShiftedCenteredGate w=n:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [bShiftedCenteredGate] using h0.symm
    · simp [bShiftedCenteredGate,w,Fin.append_left]
  have hwr:normReadPart33 w=c:=by
    funext j
    exact Fin.append_right _ _ j
  have hshift (j:Fin 8):shiftVecLin (-t) (normBasis25 .product20 n j)=
      polyToE32 ((normPolyBasis25 .product20 n j).comp (X+C (-t))) := by
    exact shiftVec32_poly (-t) (hasCap_mono
      ((wirePolyBasis35_triangular .product20 0).2.1 j) (normPolyBasis25_triangular .product20 n j).1)
  have hs:=congrArg (shiftVecLin (-t)) hc
  rw [map_sum,hpe] at hs
  simp_rw [map_smul,hshift] at hs
  have he:∀ k:Fin 33,MvPolynomial.aeval w (bShiftedCenteredEval k)=p k:=by
    intro k
    rw [bShiftedCenteredEval_exact,bShiftedCenteredOutput,hwg,hwr,hw0,finsetSum_coeff]
    simp_rw [normBasis25R_real,Polynomial.coeff_C_mul]
    have h:=congrFun hs k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] using h
  have hOut:(fun k=>MvPolynomial.aeval w (bShiftedCenteredEval k))=p:=funext he
  have hInd:AlgebraicIndependent ℚ w :=
    polynomial_input_independent33 bShiftedCenteredEval w (by rw [hOut];exact hi)
  have hTail:=hInd.comp (fun j:Fin 24=>Fin.castAdd 8 j.succ)
    (fun a b hab=>Fin.succ_inj.mp (Fin.castAdd_inj.mp hab))
  have hFun:w ∘ (fun j:Fin 24=>Fin.castAdd 8 j.succ)=(fun j:Fin 24=>n j.succ):=by
    funext j
    simp [w,Function.comp_apply,Fin.append_left]
  rwa [hFun] at hTail

#print axioms bShiftedCenteredTail_independent
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source ACRawFiberPolynomial
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 600000

/-- True algebraic genericity prohibits the A residual equation j=qω.
An exact rational evaluation certifies the nonzero polynomial, independently
of the raw prefix, so no omitted genericity assumption is introduced. -/
theorem aRawGuard_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    u 19≠u 24 ∧ u 18-u 23-(u 19-u 24)*u 14≠0 := by
  have hpoly (f:MvPolynomial (Fin 25) ℚ) (h:f≠0) : MvPolynomial.aeval u f≠0 := by
    intro hz
    exact h ((algebraicIndependent_iff_injective_aeval.mp hi) (hz.trans (map_zero _).symm))
  let g : MvPolynomial (Fin 25) ℚ := MvPolynomial.X 19-MvPolynomial.X 24
  let f : MvPolynomial (Fin 25) ℚ := MvPolynomial.X 18-MvPolynomial.X 23-
    (MvPolynomial.X 19-MvPolynomial.X 24)*MvPolynomial.X 14
  have hg : g≠0 := by
    intro h
    have e:=congrArg (MvPolynomial.aeval (fun i:Fin 25=>if i=19 then (1:ℚ) else 0)) h
    norm_num [g] at e
  have hf : f≠0 := by
    intro h
    have e:=congrArg (MvPolynomial.aeval (fun i:Fin 25=>if i=18 then (1:ℚ) else 0)) h
    norm_num [f] at e
  refine ⟨?_,?_⟩
  · have h:=hpoly g hg
    simpa [g,sub_ne_zero] using h
  · have h:=hpoly f hf
    simpa [f] using h

/-- Actual polynomial numerator for the C guard. No divisions, so generic
nonvanishing follows from one rational witness. -/
def cRawGuardNum {R:Type*} [CommRing R] (u:Fin 25→R) : R :=
  let h:=u 1; let B:=u 2; let χ:=u 3; let δ:=u 5; let ε:=u 4
  let t8:=δ*h+u 8
  let t6:=δ*u 8+u 7+ε*B-t8*h
  let t5:=ε*u 8+u 6+δ*χ-t8*B
  let t3:=δ*u 6+ε*u 7-t8*χ
  let a:=2*δ-h; let b:=2*ε-B; let c:=-χ+2*δ*ε
  let D:=c-ε*a-δ*b
  let V0:=B*ε-t6-h^2*δ
  let V1:=χ*δ-t5-h*δ*B
  let V2:=-t3-h*δ*χ
  let j:=u 12-u 16
  let l:=u 10-u 14-δ*(u 11-u 15)
  D*l+j*(D*V0-a*(V2-ε*V0-δ*V1))

lemma cRawGuardNum_map {R S : Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (u:Fin 25→R) : f (cRawGuardNum u)=cRawGuardNum (f ∘ u) := by
  simp [cRawGuardNum,map_ofNat]

theorem cRawGuardNum_generic (u:Fin 25→ℝ) (hi:AlgebraicIndependent ℚ u) :
    cRawGuardNum u≠0 := by
  let f:=cRawGuardNum (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℚ)
  have hf:f≠0 := by
    intro hz
    let w:Fin 25→ℚ:=fun i=>if i=3 ∨ i=10 then 1 else 0
    have he:=congrArg (MvPolynomial.aeval w) hz
    rw [map_zero] at he
    change MvPolynomial.aeval w f=0 at he
    unfold f at he
    change (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ).toRingHom (cRawGuardNum MvPolynomial.X)=0 at he
    rw [cRawGuardNum_map (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ).toRingHom] at he
    have hm : (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ) ∘ MvPolynomial.X=w :=
      funext fun i=>MvPolynomial.aeval_X _ _
    change cRawGuardNum ((MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℚ) ∘ MvPolynomial.X)=0 at he
    rw [hm] at he
    norm_num [cRawGuardNum,w] at he
  intro hz
  have he : MvPolynomial.aeval u f=0 := by
    unfold f
    change (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ).toRingHom (cRawGuardNum MvPolynomial.X)=0
    rw [cRawGuardNum_map (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ).toRingHom]
    have hm : (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ) ∘ MvPolynomial.X=u :=
      funext fun i=>MvPolynomial.aeval_X _ _
    change cRawGuardNum ((MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ→ₐ[ℚ] ℝ) ∘ MvPolynomial.X)=0
    rwa [hm]
  exact hf ((algebraicIndependent_iff_injective_aeval.mp hi) (he.trans (map_zero _).symm))


#print axioms aRawGuard_generic
#print axioms cRawGuardNum_generic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.ABoundaryAccess
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
abbrev AEdgeCoords := ℝ × ℝ × (ℝ × ℝ × ℝ)
/-- The three actual A exceptional coordinate equations in §4. The free quartic
coordinate is retained separately from the two residual low coordinates. -/
def aEdgeRetainedPositive (a b ω pQ pS pX:ℝ) : Set AEdgeCoords :=
  {z | 0<z.1 ∧ ((z.2.2.1-z.1*ω)≠0 ∨
    (z.2.2.2.1-z.1*pS-(z.2.1-z.1*pQ)*a)≠0 ∨
    (z.2.2.2.2-z.1*pX-(z.2.1-z.1*pQ)*b)≠0)}
def aEdgeUnshear (a b ω pQ pS pX:ℝ) (z:AEdgeCoords) : AEdgeCoords :=
  (z.1,z.2.1,(z.2.2.1+z.1*ω,
    z.2.2.2.1+z.1*pS+(z.2.1-z.1*pQ)*a,
    z.2.2.2.2+z.1*pX+(z.2.1-z.1*pQ)*b))
theorem aEdgeUnshear_continuous (a b ω pQ pS pX:ℝ) :
    Continuous (aEdgeUnshear a b ω pQ pS pX) := by
  unfold aEdgeUnshear
  fun_prop

theorem realTriple_punctured_pathConnected : IsPathConnected ({0}ᶜ : Set (ℝ×ℝ×ℝ)) := by
  let U : Set (ℝ×ℝ×ℝ) := Set.univ ×ˢ ({0}ᶜ : Set (ℝ×ℝ))
  have hU : IsPathConnected U := isPathConnected_univ.prod realPair_punctured_pathConnected
  have hUs : U ⊆ ({0}ᶜ : Set (ℝ×ℝ×ℝ)) := by
    intro x hx
    change x≠0
    rintro rfl
    exact hx.2 rfl
  have hbase : (1,1,1)∈U := ⟨Set.mem_univ _,by
    change ((1,1):ℝ×ℝ)≠0
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1⟩
  refine ⟨(1,1,1),hUs hbase,?_⟩
  intro z hz
  by_cases hz' : z.2≠0
  · exact (hU.joinedIn _ hbase _ ⟨Set.mem_univ _,hz'⟩).mono hUs
  have hx : z.1≠0 := by
    intro h
    exact hz (Prod.ext h (not_not.mp hz'))
  let V : Set (ℝ×ℝ×ℝ) := {z.1} ×ˢ Set.univ
  have hV : IsPathConnected V := (isPathConnected_singleton z.1).prod isPathConnected_univ
  have hVs : V⊆({0}ᶜ : Set (ℝ×ℝ×ℝ)) := by
    intro x h
    change x≠0
    rintro rfl
    exact hx (Eq.symm h.1)
  have hm : (z.1,1,1)∈U := ⟨Set.mem_univ _,hbase.2⟩
  exact ((hU.joinedIn _ hbase _ hm).mono hUs).trans
    ((hV.joinedIn (z.1,1,1) ⟨rfl,Set.mem_univ _⟩ z ⟨rfl,Set.mem_univ _⟩).mono hVs)

theorem aEdgeRetainedPositive_pathConnected (a b ω pQ pS pX:ℝ) :
    IsPathConnected (aEdgeRetainedPositive a b ω pQ pS pX) := by
  let D : Set AEdgeCoords := Set.Ioi 0 ×ˢ (Set.univ ×ˢ ({0}ᶜ : Set (ℝ×ℝ×ℝ)))
  have hD : IsPathConnected D := ((convex_Ioi (0:ℝ)).isPathConnected ⟨1,by norm_num⟩).prod
    (isPathConnected_univ.prod realTriple_punctured_pathConnected)
  have he : aEdgeRetainedPositive a b ω pQ pS pX = aEdgeUnshear a b ω pQ pS pX '' D := by
    ext z
    rcases z with ⟨q,cQ,j,cS,cX⟩
    constructor
    · rintro ⟨hq,hg⟩
      refine ⟨(q,cQ,j-q*ω,cS-q*pS-(cQ-q*pQ)*a,cX-q*pX-(cQ-q*pQ)*b),⟨hq,Set.mem_univ _,?_⟩,?_⟩
      · change (j-q*ω,cS-q*pS-(cQ-q*pQ)*a,cX-q*pX-(cQ-q*pQ)*b)≠0
        intro h
        rcases hg with h1|h2|h3
        · exact h1 (congrArg Prod.fst h)
        · exact h2 (congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) h)
        · exact h3 (congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) h)
      · unfold aEdgeUnshear
        simp
        constructor <;> ring
    · rintro ⟨⟨q',cQ',r,s,t⟩,⟨hq',_,hn⟩,h⟩
      change (r,s,t)≠0 at hn
      have hq := congrArg Prod.fst h
      have hQ := congrArg (fun z:AEdgeCoords=>z.2.1) h
      have hj := congrArg (fun z:AEdgeCoords=>z.2.2.1) h
      have hs := congrArg (fun z:AEdgeCoords=>z.2.2.2.1) h
      have ht := congrArg (fun z:AEdgeCoords=>z.2.2.2.2) h
      change q'=q at hq
      change cQ'=cQ at hQ
      change r+q'*ω=j at hj
      change s+q'*pS+(cQ'-q'*pQ)*a=cS at hs
      change t+q'*pX+(cQ'-q'*pQ)*b=cX at ht
      subst q';subst cQ'
      refine ⟨hq',?_⟩
      change j-q*ω≠0 ∨ cS-q*pS-(cQ-q*pQ)*a≠0 ∨ cX-q*pX-(cQ-q*pQ)*b≠0
      by_contra hbad
      push Not at hbad
      apply hn
      exact Prod.ext (by change r=0; linarith [hbad.1])
        (Prod.ext (by change s=0; linarith [hbad.2.1]) (by change t=0; linarith [hbad.2.2]))
  rw [he]
  exact hD.image (aEdgeUnshear_continuous a b ω pQ pS pX)

#print axioms aEdgeRetainedPositive_pathConnected
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.AZeroBoundaryPath
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def aEdgeRetained (p:PrefixParams) (a b ω pQ pS pX:ℝ) : Set AEdgeCoords :=
  aEdgeRetainedPositive a b ω pQ pS pX ∪
    {z | z.1=0 ∧ 0<z.2.2.1 ∧
      (cGuard1 p z.2.2.1 (z.2.2.2.1-p.delta*z.2.1)≠0 ∨
       cGuard2 p z.2.2.1 (z.2.2.2.2-p.eps*z.2.1)≠0)}

theorem aEdgeRetained_pathConnected (p:PrefixParams) (a b ω pQ pS pX:ℝ) :
    IsPathConnected (aEdgeRetained p a b ω pQ pS pX) := by
  let S := aEdgeRetainedPositive a b ω pQ pS pX
  let U := aEdgeRetained p a b ω pQ pS pX
  have hS := aEdgeRetainedPositive_pathConnected a b ω pQ pS pX
  have hSU:S⊆U := Set.subset_union_left
  obtain ⟨x,hx,hh⟩ := hS
  refine ⟨x,hSU hx,?_⟩
  intro y hy
  rcases hy with hy|hy
  · exact (hh hy).mono hSU
  rcases y with ⟨q,cQ,j,cS,cX⟩
  rcases hy with ⟨hq,hj,hg⟩
  change q=0 at hq
  change 0<j at hj
  subst q
  let d := j/(|ω|+1)
  have hd:0<d := div_pos hj (by positivity)
  let curve : ℝ→AEdgeCoords := fun t=>(t,cQ,j,cS,cX)
  have hcont:Continuous curve := by unfold curve; fun_prop
  have hpath:IsPathConnected (curve '' Set.Icc 0 d) :=
    ((convex_Icc (0:ℝ) d).isPathConnected ⟨0,by simp [hd.le]⟩).image hcont
  have hsub:curve '' Set.Icc 0 d⊆U := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases ht0:t=0
    · subst t
      exact Or.inr ⟨rfl,hj,hg⟩
    have htpos:0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hjt:0<j-t*ω := by
      have hdident : d*(|ω|+1)=j := div_mul_cancel₀ _ (by positivity)
      have hmul:=mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ω)
      have hm:=mul_le_mul_of_nonneg_left (le_abs_self ω) ht.1
      nlinarith
    exact Or.inl ⟨htpos,Or.inl hjt.ne'⟩
  have hdS:curve d∈S := by
    have hdident : d*(|ω|+1)=j := div_mul_cancel₀ _ (by positivity)
    have hm:=mul_le_mul_of_nonneg_left (le_abs_self ω) hd.le
    have hjd:0<j-d*ω := by nlinarith
    exact ⟨hd,Or.inl hjd.ne'⟩
  exact ((hh hdS).mono hSU).trans
    ((hpath.joinedIn _ ⟨d,⟨hd.le,le_rfl⟩,rfl⟩ _ ⟨0,⟨le_rfl,hd.le⟩,rfl⟩).mono hsub)

#print axioms aEdgeRetained_pathConnected
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4
