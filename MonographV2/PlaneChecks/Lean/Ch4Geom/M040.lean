module
public import Ch4Geom.M039
public import Ch4Geom.M028
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Source BGeneralSeamRelativeClosure
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- The true compactified centered family has no additional local branch:
the inverse is continuous on the actual open guard and exact on all
normalized finite points, which really are dense in this centered slice. -/
theorem seamInverse_relative_right {P : Mat33} (hP : P∈BOrdinary)
    (hc : bProjectorCenter P=0) (hg : seamInverseGuard P) :
    seam24Proj (seam24Inverse P)=P := by
  obtain ⟨a,ha,hlim⟩ := centered_actual_B_dense hP hc
  have he : ∀ᶠ n in atTop,seam24Proj (seam24Inverse (normProj25 .product20 (a n)))=normProj25 .product20 (a n) := by
    filter_upwards [hlim.eventually (seamInverseGuard_eventually hg)] with n hn
    exact seamActual_inverse (a n) (ha n) hn
  have hD : (seam24Prefix (seam24Inverse P)).D0_drop≠0 := by rw [seam24Inverse_prefix]; exact hg.2.1
  have h1 := (seam24Proj_continuousAt _ hD).tendsto.comp ((seamInverseGuard_continuousAt hg).tendsto.comp hlim)
  have h2 : Tendsto (seam24Proj ∘ seam24Inverse ∘ fun n=>normProj25 .product20 (a n)) atTop (𝓝 P) := hlim.congr' (he.mono fun n hn=>hn.symm)
  exact tendsto_nhds_unique h1 h2

def Seam24OpenDomain : Set Seam24 := {a | (seam24Prefix a).D0_drop≠0 ∧ seam24V a≠0 ∧ seamInverseGuard (seam24Proj a)}
def Seam24RelativeRange : Set BCenteredOrdinary := {P | seamInverseGuard P.val.val}

theorem Seam24OpenDomain_open : IsOpen Seam24OpenDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨hD,hv,hg⟩ := ha
  have hD' := seam24Domain_open.mem_nhds hD
  have hvcont : Continuous seam24V := continuous_pi fun i=>continuous_apply _
  have hv' := hvcont.continuousAt.eventually_ne hv
  have hg' := (seam24Proj_continuousAt a hD).eventually_mem (seamInverseGuard_open.mem_nhds hg)
  filter_upwards [hD',hv',hg'] with b hD hv hg
  exact ⟨hD,hv,hg⟩

theorem Seam24RelativeRange_open : IsOpen Seam24RelativeRange :=
  seamInverseGuard_open.preimage (continuous_subtypeVal.comp continuous_subtypeVal)

theorem Seam24OpenDomain_contains (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] ρ s x 0 v u w∈Seam24OpenDomain := by
  let a:=seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] ρ s x 0 v u w
  have hp : seam24Prefix a=p := by unfold a; rw [seamPack_prefix]; cases p; rfl
  have hv' : seam24V a=v := seamPack_v ..
  have hu : seam24U a=u := seamPack_u ..
  have hw : seam24W a=w := seamPack_w ..
  refine ⟨?_,?_,?_⟩
  · rwa [hp]
  · rwa [hv']
  · unfold seam24Proj
    rw [hp,hv',hu,hw]
    exact seamInverseGuard_actual_zero p hD ρ s x v hv hguard u w

#print axioms seamInverse_relative_right
#print axioms Seam24OpenDomain_open
#print axioms Seam24RelativeRange_open
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamRelativeHomeo
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def seam24RelForward (a : Seam24OpenDomain) : Seam24RelativeRange := by
  let P:=seam24Proj a.val
  have hD:=a.property.1
  have hP : P∈BOrdinary := ⟨genSeamProj_closure (seam24Prefix a.val) hD (a.val 8) (a.val 9) (a.val 10) (a.val 11)
    (seam24V a.val) (seam24U a.val) (seam24W a.val),a.property.2.2.1⟩
  have hc : bProjectorCenter P=0 := (genSeam_prefix_readout (seam24Prefix a.val) hD
    (a.val 8) (a.val 9) (a.val 10) (a.val 11) (seam24V a.val) (seam24U a.val) (seam24W a.val)).1
  exact ⟨⟨⟨P,hP⟩,hc⟩,a.property.2.2⟩

def seam24RelBackward (P : Seam24RelativeRange) : Seam24OpenDomain := by
  let Q:=P.val.val.val
  have hG : seamInverseGuard Q := P.property
  have hD : (seam24Prefix (seam24Inverse Q)).D0_drop≠0 := by rw [seam24Inverse_prefix]; exact hG.2.1
  have hv : seam24V (seam24Inverse Q)≠0 := by rw [seam24Inverse_v]; exact hG.2.2.1
  have hR : seam24Proj (seam24Inverse Q)=Q := seamInverse_relative_right P.val.val.property P.val.property hG
  refine ⟨seam24Inverse Q,hD,hv,?_⟩
  rw [hR]; exact hG

theorem seam24RelForward_continuous : Continuous seam24RelForward := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun a:Seam24OpenDomain=>seam24Proj a.val)
  apply continuous_iff_continuousAt.mpr
  intro a
  exact ContinuousAt.comp (f:=fun a:Seam24OpenDomain=>a.val) (seam24Proj_continuousAt a.val a.property.1) continuous_subtypeVal.continuousAt

theorem seam24RelBackward_continuous : Continuous seam24RelBackward := by
  apply continuous_induced_rng.mpr
  change Continuous (fun P:Seam24RelativeRange=>seam24Inverse P.val.val.val)
  apply continuous_iff_continuousAt.mpr
  intro P
  have hVal : Continuous (fun P : Seam24RelativeRange=>P.val.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  exact ContinuousAt.comp (f:=fun P:Seam24RelativeRange=>P.val.val.val) (seamInverseGuard_continuousAt P.property) hVal.continuousAt

/-- Original actual 24-dimensional centered seam chart as a relative
homeomorphism, including its τ=0 compactified slice. -/
def seam24RelativeHomeo : Seam24OpenDomain ≃ₜ Seam24RelativeRange where
  toFun := seam24RelForward
  invFun := seam24RelBackward
  left_inv a := by
    apply Subtype.ext
    change seam24Inverse (seam24Proj a.val)=a.val
    exact seam24Inverse_exact_guard a.val a.property.1 a.property.2.1 a.property.2.2
  right_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change seam24Proj (seam24Inverse P.val.val.val)=P.val.val.val
    exact seamInverse_relative_right P.val.val.property P.val.property P.property
  continuous_toFun := seam24RelForward_continuous
  continuous_invFun := seam24RelBackward_continuous

#print axioms seam24RelativeHomeo
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamRelative25Homeo
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 300000

/-- The free-center lift of the true centered relative seam chart. -/
def Seam25RelativeRange : Set BOrdinary := BCenterJoin '' ((Set.univ : Set ℝ)×ˢSeam24RelativeRange)

theorem Seam25RelativeRange_open : IsOpen Seam25RelativeRange :=
  BCenterJoin_open Seam24RelativeRange_open _ isOpen_univ

def seam25RelativeHomeo : (ℝ×Seam24OpenDomain) ≃ₜ Seam25RelativeRange :=
  (Homeomorph.prodCongr (Homeomorph.Set.univ ℝ).symm seam24RelativeHomeo).trans
    ((Homeomorph.Set.prod (Set.univ : Set ℝ) Seam24RelativeRange).symm.trans
      (BOrdinaryCenterHomeo.image ((Set.univ : Set ℝ)×ˢSeam24RelativeRange)))

/-- This is the actual original projector, not merely an abstract product
homeomorphism unrelated to the original raw gate space. -/
theorem seam25RelativeHomeo_actual (z : ℝ×Seam24OpenDomain) :
    (seam25RelativeHomeo z).val.val=seam25Proj (z.1,z.2.val) := rfl

#print axioms seam25RelativeHomeo
#print axioms seam25RelativeHomeo_actual
#print axioms Seam25RelativeRange_open
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamGramFormula
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- The actual original orthogonal projector is the rational Gram formula.
This removes Gram--Schmidt normalization from differentiability proofs. -/
theorem projOfFrame_gramSchmidt8_gram_formula (G : Fin 8→E32) (hG : LinearIndependent ℝ G) :
    projOfFrame (gramSchmidt8 G)=coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ := by
  let F:=gramSchmidt8 G
  let P:=projOfFrame F
  obtain ⟨hF,hspan⟩:=span_gramSchmidt8 hG
  have hP : P∈Gr8 := ⟨F,hF,rfl⟩
  have hfix : ∀ x:E32,matVec33 P x∈Submodule.span ℝ (Set.range G) := by
    intro x
    rw [←hspan,←subspaceOfProj_projOfFrame hF,mem_subspaceOfProj_iff,←matVec33_matMul33,projOfFrame_idem hF]
  have hAnn (x:E32) : gramAnn G (matVec33 P x)=0 := (gramAnn_ker_iff hG _).mpr (hfix x)
  have horth (x:E32) : (coeffColumns G)ᵀ *ᵥ (x-matVec33 P x)=0 := by
    have hz:=matVec33_sub_self_perp hP x
    have hh := (matVec33_projOfFrame_eq_zero_iff hF _).mp hz
    funext i
    have hi : G i∈Submodule.span ℝ (Set.range F) := by rw [hspan]; exact Submodule.subset_span ⟨i,rfl⟩
    have hd := hh (G i) hi
    rw [dot33_comm] at hd
    exact hd
  have hA (x:E32) : gramAnn G (x-matVec33 P x)=x-matVec33 P x := by
    change ((1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ : Matrix (Fin 33) (Fin 33) ℝ)*ᵥ (x-matVec33 P x))=_
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,horth,Matrix.mulVec_zero,Matrix.mulVec_zero,sub_zero]
  have he (x:E32) : gramAnn G x=x-matVec33 P x := by
    have h:=hA x
    rw [map_sub,hAnn,sub_zero] at h
    exact h
  ext i j
  have hf (A:Mat33) : A i j=matVec33 A (ebasis j) i := by unfold matVec33 ebasis; simp
  change P i j=(coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ) i j
  rw [hf P,hf (coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ)]
  have hh:=he (ebasis j)
  change ((1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ : Matrix (Fin 33) (Fin 33) ℝ)*ᵥ ebasis j)=ebasis j-matVec33 P (ebasis j) at hh
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hh
  have hi:=congrFun hh i
  change ebasis j i-matVec33 (coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ) (ebasis j) i=ebasis j i-matVec33 P (ebasis j) i at hi
  linarith

theorem seam24Proj_gram_formula (a : Seam24) :
    seam24Proj a=coeffColumns (seam24Basis a)*(coeffGram (seam24Basis a))⁻¹*(coeffColumns (seam24Basis a))ᵀ :=
  projOfFrame_gramSchmidt8_gram_formula (seam24Basis a) (genSeamBasis_independent ..)

#print axioms seam24Proj_gram_formula
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BGeneralSeamRationalSmooth
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Matrix Set Filter Topology
noncomputable section
set_option maxHeartbeats 500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞} {a:E}

theorem smoothFiniteSum {ι:Type*} (s:Finset ι) (f:ι→E→ℝ)
    (h:∀ i∈s,ContDiffAt ℝ n (f i) a) : ContDiffAt ℝ n (fun z=>∑ i∈s,f i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))

theorem smoothFiniteProd {ι:Type*} (s:Finset ι) (f:ι→E→ℝ)
    (h:∀ i∈s,ContDiffAt ℝ n (f i) a) : ContDiffAt ℝ n (fun z=>∏ i∈s,f i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))

theorem smoothMatDet {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:E→Matrix ι ι ℝ} (hA:∀ i j,ContDiffAt ℝ n (fun z=>A z i j) a) :
    ContDiffAt ℝ n (fun z=>(A z).det) a := by
  simp only [Matrix.det_apply']
  apply smoothFiniteSum
  intro σ _
  exact contDiffAt_const.mul (smoothFiniteProd _ _ fun i _=>hA (σ i) i)

theorem smoothMatInv {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:E→Matrix ι ι ℝ} (hA:∀ i j,ContDiffAt ℝ n (fun z=>A z i j) a)
    (hd:(A a).det≠0) (i j:ι) :
    ContDiffAt ℝ n (fun z=>(A z)⁻¹ i j) a := by
  have hDet:=smoothMatDet hA
  have hAdj : ContDiffAt ℝ n (fun z=>(A z).adjugate i j) a := by
    simp only [Matrix.adjugate_apply]
    apply smoothMatDet
    intro r c
    by_cases hr:r=j
    · subst r
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hr]
      exact hA r c
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact (hDet.inv hd).mul hAdj

theorem smoothMatMul {ι κ ν:Type*} [Fintype κ]
    {A:E→Matrix ι κ ℝ} {B:E→Matrix κ ν ℝ}
    (hA:∀ i j,ContDiffAt ℝ n (fun z=>A z i j) a)
    (hB:∀ i j,ContDiffAt ℝ n (fun z=>B z i j) a) (i:ι) (j:ν) :
    ContDiffAt ℝ n (fun z=>(A z*B z) i j) a := by
  simp only [Matrix.mul_apply]
  exact smoothFiniteSum _ _ fun k _=>(hA i k).mul (hB k j)

#print axioms smoothMatInv
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralSeamSmoothL
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Matrix Set Polynomial Topology Filter
noncomputable section
set_option maxHeartbeats 400000

theorem seam24Lcoords_smooth (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun z:Seam24=>genSeamLcoords (seam24Prefix z) (z 11) (seam24V z)) a := by
  let J := fun z:Seam24=>J_mat (seam24Prefix z) (seam24Prefix z).delta (seam24Prefix z).eps
  have hJdet : (J a).det≠0 := by change (J_mat _ _ _).det≠0; rw [det_J_L0]; exact neg_ne_zero.mpr h
  have hJ (i j:Fin 3) : ContDiffAt ℝ n (fun z=>J z i j) a := by
    fin_cases i <;> fin_cases j <;> simp [J,J_mat,seam24Prefix,PrefixParams.delta,PrefixParams.eps] <;> fun_prop
  have hjInv (i j:Fin 3) := smoothMatInv hJ hJdet i j
  let rhs:=fun z:Seam24=>z 11 • seam24V z-seamB0 (seam24Prefix z)
  have hr (i:Fin 3) : ContDiffAt ℝ n (fun z=>rhs z i) a := by
    fin_cases i
    · change ContDiffAt ℝ n (fun z:Seam24=>z 11*z 12-(z 1*(z 4-z 1)-z 3*z 0^2+z 0^3-z 5)) a; fun_prop
    · change ContDiffAt ℝ n (fun z:Seam24=>z 11*z 13-(-z 1*z 3*z 0+z 1*z 0^2+z 2*(z 3-z 0)-z 6)) a; fun_prop
    · change ContDiffAt ℝ n (fun z:Seam24=>z 11*z 14-(-z 2*z 3*z 0+z 2*z 0^2-z 7)) a; fun_prop
  have hprod : ContDiffAt ℝ n (fun z:Seam24=>(J z)⁻¹ *ᵥ rhs z) a := by
    apply contDiffAt_pi.mpr; intro i
    change ContDiffAt ℝ n (fun z=>∑ j:Fin 3,(J z)⁻¹ i j*(rhs z j)) a
    exact smoothFiniteSum _ _ (fun j _=>(hjInv i j).mul (hr j))
  apply hprod.congr_of_eventuallyEq
  filter_upwards [seam24Domain_open.mem_nhds h] with z hz
  exact genSeamLcoords_inverse_formula _ hz _ _

#print axioms seam24Lcoords_smooth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeamSmoothFrame
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology Filter
noncomputable section
set_option maxHeartbeats 250000
variable {n:WithTop ℕ∞}
private def SmoothRows (n:WithTop ℕ∞) (a : Seam24) (f : Seam24→ℝ[X]) : Prop :=
  ∀ k : ℕ, ContDiffAt ℝ n (fun z=> (f z).coeff k) a
private theorem smConst (a : Seam24) (P : ℝ[X]) : SmoothRows n a (fun _=>P) :=
  fun _ => contDiffAt_const
private theorem smC (a : Seam24) {f : Seam24→ℝ} (hf : ContDiffAt ℝ n f a) :
    SmoothRows n a (fun z=>C (f z)) := by
  intro k
  cases k with
  | zero => simpa only [coeff_C_zero] using hf
  | succ k => simpa only [coeff_C_succ] using (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(0:ℝ)) a)
private theorem smAdd {a : Seam24} {f g : Seam24→ℝ[X]} (hf : SmoothRows n a f) (hg : SmoothRows n a g) :
    SmoothRows n a (fun z=>f z+g z) := by intro k; simp only [coeff_add]; exact (hf k).add (hg k)
private theorem smMul {a : Seam24} {f g : Seam24→ℝ[X]} (hf : SmoothRows n a f) (hg : SmoothRows n a g) :
    SmoothRows n a (fun z=>f z*g z) := by
  intro k
  simp only [coeff_mul]
  have hsum (s : Finset (ℕ×ℕ)) : ContDiffAt ℝ n (fun z=>∑ ij∈s,(f z).coeff ij.1*(g z).coeff ij.2) a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using contDiffAt_const
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      exact ((hf ij.1).mul (hg ij.2)).add ih
  exact hsum _

theorem seam24Basis_smooth (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seam24Basis a := by
  have hC (i : Fin 24) : SmoothRows n a (fun z=>C (z i)) := smC a (contDiff_apply ℝ (fun _ : Fin 24=>ℝ) i).contDiffAt
  have hX := smConst (n:=n) a (X:ℝ[X])
  have hS := smConst (n:=n) a S_poly
  have hQ := smConst (n:=n) a Q_poly
  have hH : SmoothRows n a (fun z=>H_drop (seam24Prefix z)) := by
    change SmoothRows n a (fun z=>X^8+C (z 0)*X^6+C (z 1)*X^5+C (z 2)*X^3)
    exact smAdd (smAdd (smAdd (smConst (n:=n) a (X^8)) (smMul (hC 0) (smConst (n:=n) a (X^6)))) (smMul (hC 1) (smConst (n:=n) a (X^5)))) (smMul (hC 2) (smConst (n:=n) a (X^3)))
  have hg : ContDiff ℝ n (fun z : Seam24=>(seam24Prefix z).g) := by
    unfold PrefixParams.g PrefixParams.delta PrefixParams.eps seam24Prefix; fun_prop
  have hT : SmoothRows n a (fun z=>T_drop (seam24Prefix z)) := by
    change SmoothRows n a (fun z=>X^12+C (z 3)*X^10+C (z 4)*X^9+C (seam24Prefix z).g*X^7+C (z 5)*X^6+C (z 6)*X^5+C (z 7)*X^3)
    exact smAdd (smAdd (smAdd (smAdd (smAdd (smAdd (smConst (n:=n) a (X^12)) (smMul (hC 3) (smConst (n:=n) a (X^10))))
      (smMul (hC 4) (smConst (n:=n) a (X^9)))) (smMul (smC a hg.contDiffAt) (smConst (n:=n) a (X^7))))
      (smMul (hC 5) (smConst (n:=n) a (X^6)))) (smMul (hC 6) (smConst (n:=n) a (X^5)))) (smMul (hC 7) (smConst (n:=n) a (X^3)))
  have hl (i : Fin 3) : SmoothRows n a (fun z=>C (genSeamLcoords (seam24Prefix z) (z 11) (seam24V z) i)) :=
    smC a ((contDiff_apply ℝ (fun _ : Fin 3=>ℝ) i).contDiffAt.comp a (seam24Lcoords_smooth a h n))
  have hL : SmoothRows n a (fun z=>genSeamL (seam24Prefix z) (z 11) (seam24V z)) := by
    unfold genSeamL eplusPoly
    exact smAdd (smAdd (smMul (hl 0) hQ) (smMul (hl 1) hS)) (smMul (hl 2) hX)
  have hv : SmoothRows n a (fun z=>polyOf3 (seam24V z)) := by
    change SmoothRows n a (fun z=>C (z 12)*X^6+C (z 13)*X^5+C (z 14)*X^3)
    exact smAdd (smAdd (smMul (hC 12) (smConst (n:=n) a (X^6))) (smMul (hC 13) (smConst (n:=n) a (X^5)))) (smMul (hC 14) (smConst (n:=n) a (X^3)))
  have hψ : SmoothRows n a (fun z=>eplusPoly 0 (z 9) (z 10)) := by
    unfold eplusPoly
    exact smAdd (smAdd (smConst (n:=n) a (C 0*Q_poly)) (smMul (hC 9) hS)) (smMul (hC 10) hX)
  have hM : SmoothRows n a (fun z=>genSeamM (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z)) := by
    unfold genSeamM M_B_seam_poly
    exact smAdd (smMul (smAdd (smAdd hT (smMul (hC 8) hH)) hψ) (smAdd hH hL)) hv
  have hU : SmoothRows n a (fun z=>genSeamU (seam24Prefix z) (seam24U z)) := by
    change SmoothRows n a (fun z=>C (z 19)*T_drop (seam24Prefix z)+C (z 18)*H_drop (seam24Prefix z)+
       (C (z 17)*Q_poly+C (z 16)*S_poly+C (z 15)*X))
    exact smAdd (smAdd (smMul (hC 19) hT) (smMul (hC 18) hH))
      (smAdd (smAdd (smMul (hC 17) hQ) (smMul (hC 16) hS)) (smMul (hC 15) hX))
  have hW : SmoothRows n a (fun z=>genSeamW (seam24Prefix z) (seam24W z)) := by
    change SmoothRows n a (fun z=>C (z 23)*H_drop (seam24Prefix z)+(C (z 22)*Q_poly+C (z 21)*S_poly+C (z 20)*X))
    exact smAdd (smMul (hC 23) hH)
      (smAdd (smAdd (smMul (hC 22) hQ) (smMul (hC 21) hS)) (smMul (hC 20) hX))
  have hZ : SmoothRows n a (fun z=>genSeamZ (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z) (seam24U z) (seam24W z)) := by
    unfold genSeamZ
    exact smMul (smAdd hM hU) (smAdd hT hW)
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro k
  fin_cases i
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(1:ℝ[X]).coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>(X:ℝ[X]).coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>S_poly.coeff k.val) a)
  · exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : Seam24=>Q_poly.coeff k.val) a)
  · exact hH k.val
  · exact hT k.val
  · exact hM k.val
  · exact hZ k.val

#print axioms seam24Basis_smooth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BGeneralSeamSmoothProjector
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

theorem gramProjector_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E→Fin 8→E32} (a:E) (n:WithTop ℕ∞)
    (h : ContDiffAt ℝ n G a) (hG : LinearIndependent ℝ (G a)) :
    ContDiffAt ℝ n (fun z (i j:Fin 33)=>(coeffColumns (G z)*(coeffGram (G z))⁻¹*(coeffColumns (G z))ᵀ) i j) a := by
  have hcol (i:Fin 33) (j:Fin 8) : ContDiffAt ℝ n (fun z=>coeffColumns (G z) i j) a :=
    contDiffAt_pi.mp (contDiffAt_pi.mp h j) i
  have htr (j:Fin 8) (i:Fin 33) : ContDiffAt ℝ n (fun z=>(coeffColumns (G z))ᵀ j i) a := hcol i j
  have hgram (i j:Fin 8) : ContDiffAt ℝ n (fun z=>coeffGram (G z) i j) a := smoothMatMul htr hcol i j
  have hInv := smoothMatInv hgram (coeffGram_det_ne hG)
  have hprod := smoothMatMul hcol hInv
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  exact smoothMatMul hprod htr i j

theorem seam24Proj_smooth (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seam24Proj a := by
  have hp := gramProjector_smooth a n (seam24Basis_smooth a h n) (genSeamBasis_independent
    (seam24Prefix a) (a 8) (a 9) (a 10) (a 11) (seam24V a) (seam24U a) (seam24W a))
  apply hp.congr_of_eventuallyEq
  exact Eventually.of_forall fun z=>funext fun i=>funext fun j=>congrFun (congrFun (seam24Proj_gram_formula z) i) j

theorem seam25Basis_smooth (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seam25Basis a := by
  have hG : ContDiffAt ℝ n (fun z:Seam25=>seam24Basis z.2) a :=
    (seam24Basis_smooth a.2 hD n).comp a (contDiff_snd.contDiffAt)
  have hT : ContDiffAt ℝ n (fun z:Seam25=>-z.1) a := contDiff_fst.contDiffAt.neg
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro k
  change ContDiffAt ℝ n (fun z:Seam25=>shiftVec32 (-z.1) (seam24Basis z.2 i) k) a
  simp only [shiftVec32_formula]
  exact smoothFiniteSum _ _ (fun j _=>(((contDiffAt_pi.mp (contDiffAt_pi.mp hG i) j).mul (hT.pow (j.val-k.val))).mul contDiffAt_const))

/-- Original actual 25D projector map is C^n for arbitrary n throughout
the true free-center and D0-nonzero chart, including τ=0. -/
theorem seam25Proj_smooth (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seam25Proj a := by
  have hp:=gramProjector_smooth a n (seam25Basis_smooth a hD n) (seam25Basis_independent a)
  apply hp.congr_of_eventuallyEq
  exact Eventually.of_forall fun z=>funext fun i=>funext fun j=>congrFun (congrFun ((seam25Proj_frame z).trans (projOfFrame_gramSchmidt8_gram_formula _ (seam25Basis_independent z))) i) j

#print axioms seam24Proj_smooth
#print axioms seam25Proj_smooth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source BGeneralSeamSmoothCanonical
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

theorem bCanonicalBasis_smoothAt (P : Mat33) (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n bCanonicalBasis P := by
  let d:=shapePiv8 .product20
  have hP (i j:Fin 33) : ContDiffAt ℝ n (fun Q:Mat33=>Q i j) P :=
    (contDiff_apply ℝ (fun _:Fin 33=>ℝ) j).contDiffAt.comp P (contDiff_apply ℝ (fun _:Fin 33=>E32) i).contDiffAt
  have hB (i j:Fin 8) : ContDiffAt ℝ n (fun Q:Mat33=>pivotBlock8 d Q i j) P := hP (d i) (d j)
  have hInv:=smoothMatInv hB hd
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  change ContDiffAt ℝ n (fun Q:Mat33=>∑ k:Fin 8, Q j (d k)*(pivotBlock8 d Q)⁻¹ k i) P
  exact smoothFiniteSum _ _ (fun k _=>(hP j (d k)).mul (hInv k i))

theorem bProjectorCenter_smoothAt (P:Mat33) (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n bProjectorCenter P := by
  unfold bProjectorCenter
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp (bCanonicalBasis_smoothAt P hd n) 3) 3).neg).div contDiffAt_const (by norm_num)

theorem bShift_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:E} {n:WithTop ℕ∞}
    {f:E→ℝ} {g:E→E32} (hf:ContDiffAt ℝ n f a) (hg:ContDiffAt ℝ n g a) :
    ContDiffAt ℝ n (fun z=>shiftVec32 (f z) (g z)) a := by
  apply contDiffAt_pi.mpr; intro k
  simp only [shiftVec32_formula]
  exact smoothFiniteSum _ _ (fun j _=>(((contDiffAt_pi.mp hg j).mul (hf.pow (j.val-k.val))).mul contDiffAt_const))

theorem bProjectorPrefixCoords_smoothAt (P:Mat33) (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n bProjectorPrefixCoords P := by
  have hc:=bProjectorCenter_smoothAt P hd n
  have hb:=bCanonicalBasis_smoothAt P hd n
  have hH : ContDiffAt ℝ n bProjectorH P := bShift_smoothAt hc (contDiffAt_pi.mp hb 4)
  have hT : ContDiffAt ℝ n bProjectorT P := bShift_smoothAt hc (contDiffAt_pi.mp hb 5)
  have hHc (k:Fin 33) := contDiffAt_pi.mp hH k
  have hTc (k:Fin 33) := contDiffAt_pi.mp hT k
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact hHc 6
  · exact hHc 5
  · exact hHc 3
  · exact hTc 10
  · exact hTc 9
  · exact (hTc 6).sub ((hTc 8).mul (hHc 6))
  · exact (hTc 5).sub ((hTc 8).mul (hHc 5))
  · exact (hTc 3).sub ((hTc 8).mul (hHc 3))

#print axioms bCanonicalBasis_smoothAt
#print axioms bProjectorPrefixCoords_smoothAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
