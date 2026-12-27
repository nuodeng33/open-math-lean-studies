module
public import Ch4Geom.M014
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Ch4Geom.M012
public import Ch4Geom.M002

-- Source BGeneralSeamClosure
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section

open StructureCompetition.RealProjection StructureCompetition.SemiGeometry in
theorem continuous_genSeamBasis_time (p : PrefixParams) (ρ s x : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    Continuous (fun τ : ℝ=>genSeamBasis p ρ s x τ v u w) := by
  have hid : IsPoly (fun τ : ℝ=>τ) := (PMap.linear (LinearMap.id : ℝ→ₗ[ℝ] ℝ)).scalar
  have hc (i : Fin 3) : IsPoly (fun τ : ℝ=>genSeamLcoords p τ v i) :=
    (IsPoly.const _).add (hid.mul (IsPoly.const _))
  have hC (i : Fin 3) : IsPolyRows (fun τ : ℝ=>C (genSeamLcoords p τ v i)) :=
    isPolyRows_C (hc i)
  have hL : IsPolyRows (fun τ : ℝ=>genSeamL p τ v) := by
    unfold genSeamL eplusPoly
    exact isPolyRows_add (isPolyRows_add (isPolyRows_mul (hC 0) (isPolyRows_const _))
      (isPolyRows_mul (hC 1) (isPolyRows_const _))) (isPolyRows_mul (hC 2) (isPolyRows_const _))
  have hM : IsPolyRows (fun τ : ℝ=>genSeamM p ρ s x τ v) := by
    unfold genSeamM M_B_seam_poly
    exact isPolyRows_add (isPolyRows_mul (isPolyRows_const _) (isPolyRows_add (isPolyRows_const _) hL)) (isPolyRows_const _)
  have hZ : IsPolyRows (fun τ : ℝ=>genSeamZ p ρ s x τ v u w) :=
    isPolyRows_mul (isPolyRows_add hM (isPolyRows_const _)) (isPolyRows_const _)
  apply continuous_pi
  intro i
  apply pmap_continuous
  apply pmap_polyToE32_of_isPolyRows
  fin_cases i
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact hM
  · exact hZ

theorem continuous_genSeamProj_time (p : PrefixParams) (ρ s x : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    Continuous (fun τ : ℝ=>genSeamProj p ρ s x τ v u w) := by
  let S : Set (Fin 8→E32) := Set.range (fun τ : ℝ=>genSeamBasis p ρ s x τ v u w)
  have hli : ∀ G∈S,LinearIndependent ℝ G := fun G ⟨τ,hτ⟩=>hτ ▸ genSeamBasis_independent p ρ s x τ v u w
  exact (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)).comp_continuous
    (continuous_genSeamBasis_time p ρ s x v u w) (fun τ=>⟨τ,rfl⟩)

/-- Every centered seam parameter with the original D0 guard gives a
point of the actual compactification, including τ=0, without assuming
any local manifold or openness conclusion. -/
theorem genSeamProj_closure (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    genSeamProj p ρ s x τ v u w∈OmegaB := by
  by_cases hτ : τ=0
  · subst τ
    have hc := (continuous_genSeamProj_time p ρ s x v u w).continuousAt (x:=0)
    have hfr : ∃ᶠ t in 𝓝 (0:ℝ), genSeamProj p ρ s x t v u w∈ActualSpacesB := by
      have hnt : (𝓝[≠] (0:ℝ)).NeBot := inferInstance
      have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), genSeamProj p ρ s x t v u w∈ActualSpacesB := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact genSeamProj_actual p hD ρ s x t ht v u w
      exact he.frequently.filter_mono nhdsWithin_le_nhds
    exact mem_closure_of_frequently_of_tendsto hfr hc
  · exact subset_closure (genSeamProj_actual p hD ρ s x τ hτ v u w)

#print axioms continuous_genSeamProj_time
#print axioms genSeamProj_closure
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BFiniteReturnGuardConnectivity
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set
noncomputable section

/-- Actual B finite coordinates after fixing the original prefix:
  (ρ,c,s,x), K, U, W.  The two exceptional equations are K=0
  and W=Y=(x+cε,s+cδ,c,ρ), including c=0. -/
abbrev BFixedPrefixReturn := (Fin 4→ℝ) × (Fin 3→ℝ) × (Fin 5→ℝ) × (Fin 4→ℝ)

def bReturnYCoords (eps delta : ℝ) (a:Fin 4→ℝ) : Fin 4→ℝ :=
  ![a 3+a 1*eps,a 2+a 1*delta,a 1,a 0]

def bFixedPrefixRetained (eps delta:ℝ) : Set BFixedPrefixReturn :=
  {z | z.2.1≠0 ∧ z.2.2.2≠bReturnYCoords eps delta z.1}

/-- The entire finite return with actual nonzero K and W−Y guards is connected,
not just a selected rational loop or an open set with c≠0. -/
theorem bFixedPrefixRetained_pathConnected (eps delta:ℝ) :
    IsPathConnected (bFixedPrefixRetained eps delta) := by
  let D : Set BFixedPrefixReturn :=
    Set.univ ×ˢ (({0}ᶜ : Set (Fin 3→ℝ)) ×ˢ
      (Set.univ ×ˢ ({0}ᶜ : Set (Fin 4→ℝ))))
  let f : BFixedPrefixReturn→BFixedPrefixReturn :=
    fun z=>(z.1,z.2.1,z.2.2.1,bReturnYCoords eps delta z.1+z.2.2.2)
  have h3 : 1 < Module.rank ℝ (Fin 3→ℝ) := by
    rw [←Module.finrank_eq_rank]
    simp
  have h4 : 1 < Module.rank ℝ (Fin 4→ℝ) := by
    rw [←Module.finrank_eq_rank]
    simp
  have hd : IsPathConnected D :=
    isPathConnected_univ.prod ((isPathConnected_compl_singleton_of_one_lt_rank h3 0).prod
      (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank h4 0)))
  have hf : Continuous f := by
    unfold f bReturnYCoords
    fun_prop
  have he : bFixedPrefixRetained eps delta=f '' D := by
    ext z
    rcases z with ⟨a,k,u,w⟩
    constructor
    · rintro ⟨hk,hw⟩
      refine ⟨(a,k,u,w-bReturnYCoords eps delta a),?_,?_⟩
      · exact ⟨mem_univ _,hk,mem_univ _,sub_ne_zero.mpr hw⟩
      · simp [f,add_sub_cancel]
    · rintro ⟨⟨a',k',u',w'⟩,⟨_,hk,_,hw⟩,he⟩
      change (a',k',u',bReturnYCoords eps delta a'+w')=(a,k,u,w) at he
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨hk,fun h=>hw (add_left_cancel (h.trans (add_zero _).symm))⟩
  rw [he]
  exact hd.image hf

#print axioms bFixedPrefixRetained_pathConnected
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamSixthW
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 500000

theorem genSeamV_le_V2 (p : PrefixParams) : V_sub p≤V2_sub p := by
  intro q hq
  exact Submodule.subset_span ⟨q,hq,1,Submodule.subset_span ⟨0,rfl⟩,(mul_one q).symm⟩

theorem genSeamPolyOf3_mem_V2 (p : PrefixParams) (v : Fin 3→ℝ) :
    polyOf3 v∈V2_sub p := by
  unfold polyOf3
  rw [v2_eq_span_v2Basis]
  have h6 : X^6∈Submodule.span ℝ (Set.range (v2Basis p)) := by
    refine Submodule.subset_span ⟨14,?_⟩
    change Q_poly*S_poly=X^6
    unfold Q_poly S_poly; ring
  have h5 : X^5∈Submodule.span ℝ (Set.range (v2Basis p)) := by
    refine Submodule.subset_span ⟨15,?_⟩
    change Q_poly*X=X^5
    unfold Q_poly; ring
  have h3 : X^3∈Submodule.span ℝ (Set.range (v2Basis p)) := Submodule.subset_span ⟨16,rfl⟩
  simp only [←smul_eq_C_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h6)
    (Submodule.smul_mem _ _ h5)) (Submodule.smul_mem _ _ h3)

theorem genSeamM_mem_V2 (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ) :
    genSeamM p ρ s x τ v∈V2_sub p := by
  let l := genSeamLcoords p τ v
  have hA : T_drop p+C ρ*H_drop p+eplusPoly 0 s x∈V_sub p := by
    simpa [genSeamU] using genSeamU_mem p ![x,s,0,ρ,1]
  have hB : H_drop p+genSeamL p τ v∈V_sub p := by
    simpa [genSeamU,genSeamL,l] using genSeamU_mem p ![l 2,l 1,l 0,1,0]
  change (T_drop p+C ρ*H_drop p+eplusPoly 0 s x)*(H_drop p+genSeamL p τ v)+polyOf3 v∈V2_sub p
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_,hA,_,hB,rfl⟩) (genSeamPolyOf3_mem_V2 p v)

theorem genSeamW_mem (p : PrefixParams) (w : Fin 4→ℝ) :
    genSeamW p w∈V8Plus_sub p := by
  exact (mem_V8Plus_iff p _).mpr ⟨w 3,w 2,w 1,w 0,rfl⟩

/-- Exact last-factor recovery at the true original seam: the unknown fifth
column correction and the entire earlier-factor product disappear modulo V². -/
theorem genSeamW_unique_at_zero (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u u' : Fin 5→ℝ) (w w' : Fin 4→ℝ) (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p)
    (heq : genSeamZ p ρ s x 0 v u w=genSeamZ p ρ s x 0 v u' w'+C c*genSeamM p ρ s x 0 v+q) :
    genSeamW p w=genSeamW p w' := by
  let M := genSeamM p ρ s x 0 v
  let U := genSeamU p u
  let U' := genSeamU p u'
  let W := genSeamW p w
  let W' := genSeamW p w'
  have hU : U*(T_drop p+W)∈V2_sub p := Submodule.subset_span ⟨_,genSeamU_mem p u,_,genSeamWplusT_mem p w,rfl⟩
  have hU' : U'*(T_drop p+W')∈V2_sub p := Submodule.subset_span ⟨_,genSeamU_mem p u',_,genSeamWplusT_mem p w',rfl⟩
  have hM : C c*M∈V2_sub p := by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ (genSeamM_mem_V2 p ρ s x 0 v)
  have hdiff : M*(W-W')=U'*(T_drop p+W')+C c*M+q-U*(T_drop p+W) := by
    change (M+U)*(T_drop p+W)=(M+U')*(T_drop p+W')+C c*M+q at heq
    linear_combination heq
  have hm : M*(W-W')∈V2_sub p := by
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hU' hM)
      (genSeamV_le_V2 p hq)) hU
  have hK : K_drop p (genSeamL p 0 v)=0 := by rw [genSeamK p hD,zero_smul]
  have hψ : eplusPoly 0 s x∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨0,s,x,rfl⟩
  exact sub_eq_zero.mp (B_seam_mul_mod_V2_injective p hψ (genSeamL_mem p 0 v) hK
    (hasCap_polyOf3 v) hguard (Submodule.sub_mem _ (genSeamW_mem p w) (genSeamW_mem p w')) hm)

#print axioms genSeamW_unique_at_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamJointParams
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology
noncomputable section
set_option maxHeartbeats 500000

abbrev Seam24 := Fin 24→ℝ
def seam24Prefix (a : Seam24) : PrefixParams := ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7⟩
def seam24V (a : Seam24) : Fin 3→ℝ := fun i=>a (Fin.castLE (by decide : 15≤24) (Fin.natAdd 12 i))
def seam24U (a : Seam24) : Fin 5→ℝ := fun i=>a (Fin.castLE (by decide : 20≤24) (Fin.natAdd 15 i))
def seam24W (a : Seam24) : Fin 4→ℝ := fun i=>a (Fin.natAdd 20 i)
def seam24Basis (a : Seam24) : Fin 8→E32 :=
  genSeamBasis (seam24Prefix a) (a 8) (a 9) (a 10) (a 11) (seam24V a) (seam24U a) (seam24W a)
def seam24Proj (a : Seam24) : Mat33 :=
  genSeamProj (seam24Prefix a) (a 8) (a 9) (a 10) (a 11) (seam24V a) (seam24U a) (seam24W a)

theorem cont_seam24_D0 : Continuous (fun a : Seam24=>(seam24Prefix a).D0_drop) := by
  unfold seam24Prefix PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
  fun_prop

theorem seam24Domain_open : IsOpen {a : Seam24 | (seam24Prefix a).D0_drop≠0} :=
  isOpen_ne.preimage cont_seam24_D0

theorem seam24J_cont : Continuous (fun a : Seam24=>J_mat (seam24Prefix a) (seam24Prefix a).delta (seam24Prefix a).eps) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [J_mat,seam24Prefix,PrefixParams.delta,PrefixParams.eps] <;> fun_prop


#print axioms seam24Domain_open
#print axioms seam24J_cont
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BGeneralSeamJointL
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology
noncomputable section
set_option maxHeartbeats 500000
def seamB0 (p : PrefixParams) : Fin 3→ℝ :=
  ![p.B*p.eps-p.d0*p.h^2+p.h^3-p.t6,
    -p.B*p.d0*p.h+p.B*p.h^2+p.chi*p.delta-p.t5,
    -p.chi*p.d0*p.h+p.chi*p.h^2-p.t3]

theorem seamB0_eq (p : PrefixParams) : pi8653 p (H_drop p*L0_drop p-T_drop p)=seamB0 p := by
  have hHL0 : H_drop p*L0_drop p-T_drop p =
      C (p.h*p.delta)*X^8+C (p.B*p.eps-p.t6)*X^6+C (p.chi*p.delta-p.t5)*X^5+
      C (p.chi*p.eps)*X^4+C (-p.t3)*X^3 := by
    unfold H_drop T_drop L0_drop Q_poly S_poly PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add,map_sub,map_neg,map_mul]
    ring
  rw [hHL0]
  ext i
  fin_cases i <;> rw [pi8653_apply] <;>
    simp only [seamB0,H_drop,PrefixParams.delta,
      coeff_add,coeff_C_mul,coeff_X_pow] <;> norm_num <;> ring

theorem genSeamLcoords_inverse_formula (p : PrefixParams) (hD : p.D0_drop≠0) (τ : ℝ) (v : Fin 3→ℝ) :
    genSeamLcoords p τ v = (J_mat p p.delta p.eps)⁻¹ *ᵥ (τ • v-seamB0 p) := by
  let J := J_mat p p.delta p.eps
  have hdet : J.det≠0 := by change (J_mat _ _ _).det≠0; rw [det_J_L0]; exact neg_ne_zero.mpr hD
  have h := genSeamK p hD τ v
  unfold genSeamL at h
  rw [K_affine_exact,seamB0_eq] at h
  have he : J*ᵥgenSeamLcoords p τ v=τ • v-seamB0 p := eq_sub_of_add_eq' h
  rw [←he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]

theorem seam24Lcoords_continuousAt (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) :
    ContinuousAt (fun z : Seam24=>genSeamLcoords (seam24Prefix z) (z 11) (seam24V z)) a := by
  let J := fun z : Seam24=>J_mat (seam24Prefix z) (seam24Prefix z).delta (seam24Prefix z).eps
  have hJdet : (J a).det≠0 := by change (J_mat _ _ _).det≠0; rw [det_J_L0]; exact neg_ne_zero.mpr h
  have hjinv : ContinuousAt (fun z=> (J z)⁻¹) a := by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) seam24J_cont.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hJdet
  have hv : Continuous seam24V := continuous_pi fun i=>continuous_apply _
  have hB : Continuous (fun z : Seam24=>seamB0 (seam24Prefix z)) := by
    apply continuous_pi; intro i
    fin_cases i <;> simp [seamB0,seam24Prefix,PrefixParams.delta,PrefixParams.eps] <;> fun_prop
  have hr : Continuous (fun z : Seam24=>z 11 • seam24V z-seamB0 (seam24Prefix z)) :=
    ((continuous_apply 11).smul hv).sub hB
  have hprod : ContinuousAt (fun z : Seam24=>(J z)⁻¹ *ᵥ (z 11 • seam24V z-seamB0 (seam24Prefix z))) a := by
    apply continuousAt_pi.mpr; intro i
    change ContinuousAt (fun z=>∑ j : Fin 3, (J z)⁻¹ i j * (z 11 • seam24V z-seamB0 (seam24Prefix z)) j) a
    have ht (j : Fin 3) : ContinuousAt (fun z=>(J z)⁻¹ i j * (z 11 • seam24V z-seamB0 (seam24Prefix z)) j) a :=
      ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hjinv)).mul ((continuous_apply j).continuousAt.comp hr.continuousAt)
    simp only [Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have he : (fun z=>genSeamLcoords (seam24Prefix z) (z 11) (seam24V z)) =ᶠ[𝓝 a]
      (fun z=>(J z)⁻¹ *ᵥ (z 11 • seam24V z-seamB0 (seam24Prefix z))) := by
    filter_upwards [seam24Domain_open.mem_nhds h] with z hz
    exact genSeamLcoords_inverse_formula _ hz _ _
  exact hprod.congr he.symm


#print axioms seam24Lcoords_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralSeamJointFrame
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Topology
noncomputable section
set_option maxHeartbeats 150000
-- Local coefficient continuity, using finite coefficient convolutions
-- rather than requiring a topology on infinite polynomial ring.
private def CARows (a : Seam24) (f : Seam24→ℝ[X]) : Prop :=
  ∀ k : ℕ, ContinuousAt (fun z=> (f z).coeff k) a
private theorem caConst (a : Seam24) (P : ℝ[X]) : CARows a (fun _=>P) :=
  fun _ => continuousAt_const
private theorem caC (a : Seam24) {f : Seam24→ℝ} (hf : ContinuousAt f a) :
    CARows a (fun z=>C (f z)) := by
  intro k
  cases k with
  | zero => simpa only [coeff_C_zero] using hf
  | succ k => simpa only [coeff_C_succ] using (continuousAt_const : ContinuousAt (fun _ : Seam24=>(0:ℝ)) a)
private theorem caAdd {a : Seam24} {f g : Seam24→ℝ[X]} (hf : CARows a f) (hg : CARows a g) :
    CARows a (fun z=>f z+g z) := by intro k; simp only [coeff_add]; exact (hf k).add (hg k)
private theorem caMul {a : Seam24} {f g : Seam24→ℝ[X]} (hf : CARows a f) (hg : CARows a g) :
    CARows a (fun z=>f z*g z) := by
  intro k
  simp only [coeff_mul]
  have hsum (s : Finset (ℕ×ℕ)) : ContinuousAt (fun z=>∑ ij∈s,(f z).coeff ij.1*(g z).coeff ij.2) a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      exact ((hf ij.1).mul (hg ij.2)).add ih
  exact hsum _

theorem seam24Basis_continuousAt (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) :
    ContinuousAt seam24Basis a := by
  have hC (i : Fin 24) : CARows a (fun z=>C (z i)) := caC a (continuous_apply i).continuousAt
  have hX := caConst a (X:ℝ[X])
  have hS := caConst a S_poly
  have hQ := caConst a Q_poly
  have hH : CARows a (fun z=>H_drop (seam24Prefix z)) := by
    change CARows a (fun z=>X^8+C (z 0)*X^6+C (z 1)*X^5+C (z 2)*X^3)
    exact caAdd (caAdd (caAdd (caConst a (X^8)) (caMul (hC 0) (caConst a (X^6)))) (caMul (hC 1) (caConst a (X^5)))) (caMul (hC 2) (caConst a (X^3)))
  have hg : Continuous (fun z : Seam24=>(seam24Prefix z).g) := by
    unfold PrefixParams.g PrefixParams.delta PrefixParams.eps seam24Prefix; fun_prop
  have hT : CARows a (fun z=>T_drop (seam24Prefix z)) := by
    change CARows a (fun z=>X^12+C (z 3)*X^10+C (z 4)*X^9+C (seam24Prefix z).g*X^7+C (z 5)*X^6+C (z 6)*X^5+C (z 7)*X^3)
    exact caAdd (caAdd (caAdd (caAdd (caAdd (caAdd (caConst a (X^12)) (caMul (hC 3) (caConst a (X^10))))
      (caMul (hC 4) (caConst a (X^9)))) (caMul (caC a hg.continuousAt) (caConst a (X^7))))
      (caMul (hC 5) (caConst a (X^6)))) (caMul (hC 6) (caConst a (X^5)))) (caMul (hC 7) (caConst a (X^3)))
  have hl (i : Fin 3) : CARows a (fun z=>C (genSeamLcoords (seam24Prefix z) (z 11) (seam24V z) i)) :=
    caC a ((continuous_apply i).continuousAt.comp (seam24Lcoords_continuousAt a h))
  have hL : CARows a (fun z=>genSeamL (seam24Prefix z) (z 11) (seam24V z)) := by
    unfold genSeamL eplusPoly
    exact caAdd (caAdd (caMul (hl 0) hQ) (caMul (hl 1) hS)) (caMul (hl 2) hX)
  have hv : CARows a (fun z=>polyOf3 (seam24V z)) := by
    change CARows a (fun z=>C (z 12)*X^6+C (z 13)*X^5+C (z 14)*X^3)
    exact caAdd (caAdd (caMul (hC 12) (caConst a (X^6))) (caMul (hC 13) (caConst a (X^5)))) (caMul (hC 14) (caConst a (X^3)))
  have hψ : CARows a (fun z=>eplusPoly 0 (z 9) (z 10)) := by
    unfold eplusPoly
    exact caAdd (caAdd (caConst a (C 0*Q_poly)) (caMul (hC 9) hS)) (caMul (hC 10) hX)
  have hM : CARows a (fun z=>genSeamM (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z)) := by
    unfold genSeamM M_B_seam_poly
    exact caAdd (caMul (caAdd (caAdd hT (caMul (hC 8) hH)) hψ) (caAdd hH hL)) hv
  have hU : CARows a (fun z=>genSeamU (seam24Prefix z) (seam24U z)) := by
    change CARows a (fun z=>C (z 19)*T_drop (seam24Prefix z)+C (z 18)*H_drop (seam24Prefix z)+
       (C (z 17)*Q_poly+C (z 16)*S_poly+C (z 15)*X))
    exact caAdd (caAdd (caMul (hC 19) hT) (caMul (hC 18) hH))
      (caAdd (caAdd (caMul (hC 17) hQ) (caMul (hC 16) hS)) (caMul (hC 15) hX))
  have hW : CARows a (fun z=>genSeamW (seam24Prefix z) (seam24W z)) := by
    change CARows a (fun z=>C (z 23)*H_drop (seam24Prefix z)+(C (z 22)*Q_poly+C (z 21)*S_poly+C (z 20)*X))
    exact caAdd (caMul (hC 23) hH)
      (caAdd (caAdd (caMul (hC 22) hQ) (caMul (hC 21) hS)) (caMul (hC 20) hX))
  have hZ : CARows a (fun z=>genSeamZ (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z) (seam24U z) (seam24W z)) := by
    unfold genSeamZ
    exact caMul (caAdd hM hU) (caAdd hT hW)
  apply continuousAt_pi.mpr; intro i
  apply continuousAt_pi.mpr; intro k
  fin_cases i
  · exact (continuousAt_const : ContinuousAt (fun _ : Seam24=>(1:ℝ[X]).coeff k.val) a)
  · exact (continuousAt_const : ContinuousAt (fun _ : Seam24=>(X:ℝ[X]).coeff k.val) a)
  · exact (continuousAt_const : ContinuousAt (fun _ : Seam24=>S_poly.coeff k.val) a)
  · exact (continuousAt_const : ContinuousAt (fun _ : Seam24=>Q_poly.coeff k.val) a)
  · exact hH k.val
  · exact hT k.val
  · exact hM k.val
  · exact hZ k.val

theorem seam24Proj_continuousAt (a : Seam24) (h : (seam24Prefix a).D0_drop≠0) :
    ContinuousAt seam24Proj a := by
  let S : Set (Fin 8→E32):=Set.range seam24Basis
  have hli : ∀ G∈S,LinearIndependent ℝ G := fun G ⟨z,hz⟩=>hz ▸ genSeamBasis_independent _ _ _ _ _ _ _ _
  have hc : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) S :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)
  have hh := (hc _ ⟨a,rfl⟩).comp (seam24Basis_continuousAt a h).continuousWithinAt (mapsTo_range seam24Basis Set.univ)
  exact (continuousWithinAt_univ _ _).mp hh

#print axioms seam24Domain_open
#print axioms seam24Proj_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.BGeneralSeamExclusion
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma genBSeamM_cap (p:PrefixParams) (ρ:ℝ) {ψ L v:ℝ[X]} (hψ:ψ∈EPlus_sub) (hL:L∈EPlus_sub)
    (hv:HasCap 6 v) : HasCap 20 (M_B_seam_poly p ρ ψ L v) := by
  unfold M_B_seam_poly
  exact hasCap_add (hasCap_mul
    (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
      (hasCap_mono (by decide) (ePlus_cap4 ψ hψ)))
    (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (ePlus_cap4 L hL))))
    (hasCap_mono (by decide) hv)

/-- General original K=0 seam, with the true original residual guard and D0≠0.
The chart-specific inputs are only the actual boundary projector and its concrete prefix/fifth representation. -/
theorem general_B_seam_no_C (p:PrefixParams) (hD:p.D0_drop≠0) (ρ:ℝ) {ψ L v q:ℝ[X]}
    (hψ:ψ∈EPlus_sub) (hL:L∈EPlus_sub) (hK:K_drop p L=0) (hv:HasCap 6 v)
    (hguard:v*L0_drop p∉V2_sub p) (hq:q∈V_sub p)
    {P:Mat33} (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hfix:∀ i:Fin 8,i.val<6→matVec33 P (normBasis25 .product20 (genBPrefix p) i)=normBasis25 .product20 (genBPrefix p) i)
    (hM:pivotReadBasis8 (shapePiv8 .product20) P 6=polyToE32 (M_B_seam_poly p ρ ψ L v+q))
    (u:ℕ→Fin 25→ℝ) (hlim:Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 P)) : False := by
  let u0 := genBPrefix p
  have hV : normPrefixPoly6 .product20 u0=V_sub p := by rw [centered_normPrefix_eq _ _ (genBPrefix_centered p),genBPrefix_inverse p hD]
  have hV8 : normPrefixSpan .product20 u0 5=V8_sub p := by rw [centered_B_prefix5 _ (genBPrefix_centered p),genBPrefix_inverse p hD]
  have hMcap := genBSeamM_cap p ρ hψ hL hv
  have hsum := hasCap_add hMcap (hasCap_mono (by decide : 12≤20) (mem_V_sub_props p hq).1)
  have hcap : vecCap 20 (pivotReadBasis8 (shapePiv8 .product20) P 6) := by rw [hM]; exact vecCap_polyToE32 hsum
  apply actual_rank17_no_higher_approach_boundary .product20 .product24 u0 hP hd hfix hcap
    (by decide) (by decide) (actual_centered_rank17 .product20 u0 p hV hD) _ u hlim
  intro x hx hx0 hmul
  let z := vecPoly32 x
  have hz5 : z∈normPrefixSpan .product20 u0 5 := vecPoly32_mem_prefix hx
  have hz6 : z∈normPrefixPoly6 .product20 u0 := by
    apply (show normPrefixSpan .product20 u0 5≤normPrefixPoly6 .product20 u0 from Submodule.span_mono ?_) hz5
    rintro _ ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
  have hzcap := normPrefixPoly6_cap12 .product20 u0 hz6
  have hzV : z∈V_sub p := hV ▸ hz6
  have hz8 : z∈V8_sub p := hV8 ▸ hz5
  have hz0 : z.coeff 0=0 := (vecPoly32_coeff x 0).trans hx0
  have hzPlus := V8_sub_const0_plus p hz8 hz0
  rw [hM,←polyToE32_vecPoly32 x] at hmul
  change vecProd32 (polyToE32 (M_B_seam_poly p ρ ψ L v+q)) (polyToE32 z)∈normVecProd6 .product20 u0 at hmul
  rw [vecProd32_poly _ z (hasCap_mono (by decide : 20≤32) hsum) (hasCap_mono (by decide : 12≤32) hzcap)] at hmul
  unfold normVecProd6 at hmul
  rw [normProd_eq_centered .product20 u0 p hV] at hmul
  obtain ⟨r,hr,hEq⟩ := hmul
  have he := polyToE32_inj_cap32 (hasCap_mono (by decide : 24≤32) (V2_cap24 p hr)) (hasCap_mul hsum hzcap) hEq
  rw [he,add_mul] at hr
  have hqz : q*z∈V2_sub p := Submodule.subset_span ⟨q,hq,z,hzV,rfl⟩
  have hm := Submodule.sub_mem _ hr hqz
  rw [add_sub_cancel_right] at hm
  have hz' := B_seam_mul_mod_V2_injective p hψ hL hK hv hguard hzPlus hm
  have hh := congrArg polyToE32 hz'
  rw [polyToE32_vecPoly32,map_zero] at hh
  exact hh

/-- General original seam chart consumer; both competing actual closed families excluded. -/
theorem general_B_seam_exclusive (p:PrefixParams) (hD:p.D0_drop≠0) (ρ:ℝ) {ψ L v q:ℝ[X]}
    (hψ:ψ∈EPlus_sub) (hL:L∈EPlus_sub) (hK:K_drop p L=0) (hv:HasCap 6 v)
    (hguard:v*L0_drop p∉V2_sub p) (hq:q∈V_sub p)
    {P:Mat33} (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hfix:∀ i:Fin 8,i.val<6→matVec33 P (normBasis25 .product20 (genBPrefix p) i)=normBasis25 .product20 (genBPrefix p) i)
    (hM:pivotReadBasis8 (shapePiv8 .product20) P 6=polyToE32 (M_B_seam_poly p ρ ψ L v+q))
    (hB:P∈OmegaB) : P∈OmegaB ∧ P∉OmegaA ∧ P∉OmegaC := by
  refine ⟨hB,lower_actualSpaces_closure_avoids_pivot .product20 .square16 (by decide) hd,?_⟩
  intro h
  obtain ⟨S,hS,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu' using fun i=>actualSpaces_subset_range_normProj25 .product24 (hS i)
  have ht' : Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 P) := ht.congr' (Eventually.of_forall fun i=>(hu' i).symm)
  exact general_B_seam_no_C p hD ρ hψ hL hK hv hguard hq hP hd hfix hM u ht'

#print axioms general_B_seam_no_C
#print axioms general_B_seam_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.BGeneralSeamPhysicalBridge
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem genSeam_prefixSpan (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    firstBasisSpan8 (genSeamBasis p ρ s x τ v u w) 6=Submodule.map polyToE32 (V_sub p) := by
  unfold firstBasisSpan8 V_sub
  rw [Submodule.map_span,←Set.range_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i.val,hi⟩,by fin_cases i <;> first | rfl | norm_num at hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.val,by omega⟩,i.isLt,by fin_cases i <;> rfl⟩

theorem genSeam_original_prefix_fixes (p:PrefixParams) (hD:p.D0_drop≠0) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (i:Fin 8) (hi:i.val<6) :
    matVec33 (genSeamProj p ρ s x τ v u w) (normBasis25 .product20 (genBPrefix p) i)=normBasis25 .product20 (genBPrefix p) i := by
  let G := genSeamBasis p ρ s x τ v u w
  let P := genSeamProj p ρ s x τ v u w
  have hm : normBasis25 .product20 (genBPrefix p) i∈normVecPrefix6 .product20 (genBPrefix p) := by
    rw [normVecPrefix6_eq]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  unfold normVecPrefix6 at hm
  rw [centered_normPrefix_eq _ _ (genBPrefix_centered p),genBPrefix_inverse p hD,←genSeam_prefixSpan p ρ s x τ v u w] at hm
  rw [←mem_subspaceOfProj_iff]
  have hs : firstBasisSpan8 G 6≤subspaceOfProj P := by
    unfold firstBasisSpan8
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change G j ∈ subspaceOfProj P
    rw [mem_subspaceOfProj_iff]
    exact (genSeamProj_fixes p ρ s x τ v u w).2 j
  exact hs hm

theorem genSeam_original_fifth (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    ∃ q∈V_sub p,pivotReadBasis8 (shapePiv8 .product20) (genSeamProj p ρ s x τ v u w) 6=
      polyToE32 (genSeamM p ρ s x τ v+q) := by
  let G := genSeamBasis p ρ s x τ v u w
  let P := genSeamProj p ρ s x τ v u w
  let d := shapePiv8 .product20
  let B := pivotReadBasis8 d P
  have hP := (genSeamProj_fixes p ρ s x τ v u w).1
  have hf := (genSeamProj_fixes p ρ s x τ v u w).2
  have hd := genSeamProj_pivotDet p ρ s x τ v u w
  have hrec := pivotReadBasis8_reconstruct d hP hd (hf 6)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hrec
  let S := ∑ i : Fin 6,G 6 (d i.castSucc.castSucc) • B i.castSucc.castSucc
  change G 6=S+G 6 (d 6) • B 6+G 6 (d 7) • B 7 at hrec
  have h6 : G 6 (d 6)=1 := (genSeamBasis_triangular p ρ s x τ v u w 6).2
  have h7 : G 6 (d 7)=0 := (genSeamBasis_triangular p ρ s x τ v u w 6).1 _ (by decide)
  rw [h6,h7,one_smul,zero_smul,add_zero] at hrec
  have he : B 6=G 6-S := by rw [hrec]; abel
  have hS : S∈firstBasisSpan8 B 6 := Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)
  have hspan : firstBasisSpan8 G 6=firstBasisSpan8 B 6 := by
    apply pivot_prefix_span_recovered d hP hd
    · exact fun j _=>hf j
    · exact fun j _=>(genSeamBasis_triangular p ρ s x τ v u w j).2
    · exact fun j i _ hji=>(genSeamBasis_triangular p ρ s x τ v u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hji)
  rw [←hspan,genSeam_prefixSpan p ρ s x τ v u w] at hS
  obtain ⟨r,hr,heq⟩ := hS
  refine ⟨-r,Submodule.neg_mem _ hr,?_⟩
  change B 6=polyToE32 (genSeamM p ρ s x τ v + -r)
  rw [he,←heq,map_add,map_neg]
  rfl

theorem genSeam_actual_boundary_exclusive (p:PrefixParams) (hD:p.D0_drop≠0) (ρ s x:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p) (hB:genSeamProj p ρ s x 0 v u w∈OmegaB) :
    genSeamProj p ρ s x 0 v u w∈OmegaB ∧ genSeamProj p ρ s x 0 v u w∉OmegaA ∧ genSeamProj p ρ s x 0 v u w∉OmegaC := by
  obtain ⟨q,hq,hM⟩ := genSeam_original_fifth p ρ s x 0 v u w
  have hψ : eplusPoly 0 s x∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hK : K_drop p (genSeamL p 0 v)=0 := by rw [genSeamK p hD,zero_smul]
  exact general_B_seam_exclusive p hD ρ hψ (genSeamL_mem p 0 v) hK (hasCap_polyOf3 v) hguard hq
    (genSeamProj_fixes p ρ s x 0 v u w).1 (genSeamProj_pivotDet p ρ s x 0 v u w)
    (genSeam_original_prefix_fixes p hD ρ s x 0 v u w) hM hB

#print axioms genSeam_original_fifth
#print axioms genSeam_actual_boundary_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source DropUnion.FreeCenterHomeomorphism
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma shiftPoly_cap {P:ℝ[X]} {d:ℕ} (hP:HasCap d P) (t:ℝ) : HasCap d (P.comp (X+C t)) := by
  apply natDegree_le_iff_coeff_eq_zero.mp
  have h : P.natDegree≤d := natDegree_le_iff_coeff_eq_zero.mpr hP
  exact natDegree_comp_le.trans (by rw [natDegree_X_add_C,mul_one]; exact h)

lemma shiftPoly_comp_neg (P:ℝ[X]) (t:ℝ) : (P.comp (X+C t)).comp (X+C (-t))=P := by
  rw [comp_assoc,add_comp,C_comp,X_comp]
  have h : (X+C (-t):ℝ[X])+C t=X := by rw [add_assoc,←map_add,neg_add_cancel,map_zero,add_zero]
  rw [h,comp_X]

lemma shiftVec32_inverse (t:ℝ) (x:E32) : shiftVec32 (-t) (shiftVec32 t x)=x := by
  unfold shiftVec32
  rw [vecPoly32_polyToE32 (shiftPoly_cap (vecPoly32_cap x) t),shiftPoly_comp_neg,polyToE32_vecPoly32]

lemma continuous_shiftVec_fixed (t:ℝ) : Continuous (shiftVec32 t) := by
  have h : Continuous (fun x:E32=>(t,x)) := continuous_const.prodMk continuous_id
  exact Continuous.comp (f := fun x:E32=>(t,x)) (g := fun z:ℝ×E32=>shiftVec32 z.1 z.2) continuous_shiftVec32 h

/-- Ordinary finite real coefficient topology is preserved by the exact free centering translation. -/
def shiftVec32Homeomorph (t:ℝ) : E32 ≃ₜ E32 where
  toFun := shiftVec32 t
  invFun := shiftVec32 (-t)
  left_inv := shiftVec32_inverse t
  right_inv x := by simpa only [neg_neg] using shiftVec32_inverse (-t) x
  continuous_toFun := continuous_shiftVec_fixed t
  continuous_invFun := continuous_shiftVec_fixed (-t)

lemma shiftPoly_mul (t:ℝ) (P Q:ℝ[X]) : bShiftLin t (P*Q)=bShiftLin t P*bShiftLin t Q := mul_comp .. 

#print axioms shiftVec32Homeomorph
#print axioms shiftPoly_mul
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
