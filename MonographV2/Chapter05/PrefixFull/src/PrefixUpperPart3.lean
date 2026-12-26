import PrefixFamilyModel
import Mathlib.Tactic
import PrefixUpperPart1


/- exact pending component PrefixAffineArg.lean source SHA256 4ee70e75f805c79e8bb1747eb1d461b3a9b8e1482a9df4817ff0c892be08de85; only import declarations consolidated. -/
open Polynomial Set MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom
noncomputable section
abbrev AffineParams := Fin 2 → ℝ

def affineArg (u : AffineParams) : ℝ[X] := C (u 0) * X + C (u 1)

def affineLinear (u : AffineParams) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p.comp (affineArg u)
  map_add' p q := by exact add_comp
  map_smul' c p := by simp [smul_eq_C_mul,mul_comp]

theorem affineArg_cap (u : AffineParams) : (affineArg u).natDegree≤1 := by
  unfold affineArg
  exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) ((natDegree_C _).le.trans (by omega)))

theorem affine_comp_cap (u : AffineParams) {p : ℝ[X]} {b : ℕ} (hp : p.natDegree≤b) :
    (affineLinear u p).natDegree≤b := by
  change (p.comp (affineArg u)).natDegree≤b
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp (affineArg_cap u))

def inverseAffineParams (u : AffineParams) : AffineParams := ![(u 0)⁻¹, -(u 1)/(u 0)]

theorem affineArg_inverse (u : AffineParams) (hu : u 0≠0) :
    (affineArg u).comp (affineArg (inverseAffineParams u))=X ∧
    (affineArg (inverseAffineParams u)).comp (affineArg u)=X := by
  have h₁ : u 0*(u 0)⁻¹=1 := mul_inv_cancel₀ hu
  have h₂ : u 0*(-(u 1)/u 0)+u 1=0 := by field_simp [hu]; ring
  have h₃ : (u 0)⁻¹*u 0=1 := inv_mul_cancel₀ hu
  have h₄ : (u 0)⁻¹*u 1+(-(u 1)/u 0)=0 := by field_simp [hu]; ring
  constructor
  · calc
      _ = C (u 0*(u 0)⁻¹)*X+C (u 0*(-(u 1)/u 0)+u 1) := by
        simp [affineArg,inverseAffineParams,add_comp,mul_comp,C_mul,C_add]; ring
      _ = X := by simp [h₁,h₂]
  · calc
      _ = C ((u 0)⁻¹*u 0)*X+C ((u 0)⁻¹*u 1+(-(u 1)/u 0)) := by
        simp [affineArg,inverseAffineParams,add_comp,mul_comp,C_mul,C_add]; ring
      _ = X := by simp [h₃,h₄]

theorem affineLinear_bijective (u : AffineParams) (hu : u 0≠0) :
    Function.Bijective (affineLinear u) := by
  obtain ⟨h₁,h₂⟩ := affineArg_inverse u hu
  have hl : Function.LeftInverse (affineLinear (inverseAffineParams u)) (affineLinear u) := by
    intro p
    change (p.comp (affineArg u)).comp (affineArg (inverseAffineParams u))=p
    rw [Polynomial.comp_assoc,h₁,comp_X]
  have hr : Function.RightInverse (affineLinear (inverseAffineParams u)) (affineLinear u) := by
    intro p
    change (p.comp (affineArg (inverseAffineParams u))).comp (affineArg u)=p
    rw [Polynomial.comp_assoc,h₂,comp_X]
  exact ⟨hl.injective,hr.surjective⟩

theorem affineLinear_inputs (u : AffineParams) (hu : u 0≠0) :
    (inputs ℝ).map (affineLinear u)=inputs ℝ := by
  have h1 : (1:ℝ[X])∈inputs ℝ := Submodule.subset_span (by simp)
  have hx : (X:ℝ[X])∈inputs ℝ := Submodule.subset_span (by simp)
  have ha : affineArg u∈inputs ℝ := by
    have h := (inputs ℝ).add_mem ((inputs ℝ).smul_mem (u 0) hx) ((inputs ℝ).smul_mem (u 1) h1)
    simpa [affineArg,smul_eq_C_mul] using h
  have hm1 : (1:ℝ[X])∈(inputs ℝ).map (affineLinear u) := ⟨1,h1,by simp [affineLinear]⟩
  have hmA : affineArg u∈(inputs ℝ).map (affineLinear u) := ⟨X,hx,by simp [affineLinear]⟩
  refine le_antisymm ?_ ?_
  · rw [inputs,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · simpa [affineLinear,inputs] using h1
    · simpa [affineLinear,inputs] using ha
  · rw [inputs]
    apply Submodule.span_le.mpr
    intro q hq
    simp only [mem_insert_iff,mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · exact hm1
    · let W := (inputs ℝ).map (affineLinear u)
      have hsub := W.smul_mem (u 0)⁻¹ (W.sub_mem hmA (W.smul_mem (u 1) hm1))
      have he : (u 0)⁻¹ • (affineArg u-(u 1) • (1:ℝ[X]))=X := by
        simp only [affineArg,smul_eq_C_mul,mul_one,add_sub_cancel_right]
        rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hu,C_1,one_mul]
      rwa [he] at hsub

theorem affineLinear_mul (u : AffineParams) (p q : ℝ[X]) :
    affineLinear u (p*q)=affineLinear u p*affineLinear u q := by
  change (p*q).comp (affineArg u)=p.comp (affineArg u)*q.comp (affineArg u)
  exact mul_comp p q _

theorem affineLinear_adjoin (u : AffineParams) (V : Space ℝ) (p q : ℝ[X]) :
    (adjoin V (p*q)).map (affineLinear u) =
      adjoin (V.map (affineLinear u)) (affineLinear u p*affineLinear u q) := by
  rw [adjoin,adjoin,Submodule.map_sup,Submodule.map_span,Set.image_singleton,affineLinear_mul]

/-- Actual gate-by-gate affine transport of the first four paid products.
The cut is not entered before the fourth step; no relative chart choice
or gate is hidden in the substitution. -/
theorem affine_four_history {A B : Set CutMat} {b n : ℕ} {V : Space ℝ} (u : AffineParams)
    (hu : u 0≠0) (H : FamilyHistory A b n V) (hn : n≤4) :
    FamilyHistory B b n (V.map (affineLinear u)) := by
  induction H with
  | start => rw [affineLinear_inputs u hu]; exact .start
  | @step n V f g old hf hg hb hc ih =>
    have ih' := ih (by omega)
    rw [affineLinear_adjoin]
    refine .step ih' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ ?_ (fun he=>(by omega : False).elim)
    rw [←affineLinear_mul]
    exact affine_comp_cap u hb

#print axioms affineLinear_bijective
#print axioms affine_four_history
end
end MF25.PrefixFreedom


/- exact pending component PrefixAffineFamily.lean source SHA256 a949147be12d824ecca685418f23e2face4b43b35fe7476560361cb23fa16cd1; only import declarations consolidated. -/
open Polynomial Matrix Set MF25.DoubleOrbit.Chart
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section

def affineColumn (P : CutMat) (u : AffineParams) (j : Fin 17) : ℝ[X] :=
  affineLinear u (pack (P.col j))

def affineBasis (P : CutMat) (u : AffineParams) : Mat 17 17 :=
  fun i j => (affineColumn P u j).coeff i.val

theorem affineColumn_formula (P : CutMat) (u : AffineParams) (j : Fin 17) :
    affineColumn P u j = ∑ i : Fin 17,C (P i j)*(affineArg u)^i.val := by
  unfold affineColumn affineLinear
  change (Polynomial.compRingHom (affineArg u)) (pack (P.col j))=_
  rw [pack,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  simp [Polynomial.coe_compRingHom_apply,Matrix.col]

theorem affineArg_poly : IsPolyRows affineArg := by
  unfold affineArg
  exact isPolyRows_add (isPolyRows_mul (isPolyRows_C ((PMap.proj (0:Fin 2)).scalar)) (isPolyRows_const X))
    (isPolyRows_C ((PMap.proj (1:Fin 2)).scalar))

theorem affineBasis_poly (P : CutMat) : PMap (affineBasis P) := by
  have hp (n : ℕ) : IsPolyRows (fun u : AffineParams => (affineArg u)^n) := by
    induction n with
    | zero => simpa only [pow_zero] using (isPolyRows_const (E:=AffineParams) (1:ℝ[X]))
    | succ n ih => simpa only [pow_succ] using isPolyRows_mul ih affineArg_poly
  apply pmap_pi
  intro i
  apply pmap_real_pi
  intro j
  change IsPoly (fun u => (affineColumn P u j).coeff i.val)
  have he : (fun u : AffineParams => (affineColumn P u j).coeff i.val) =
      fun u => ∑ t : Fin 17,(C (P t j)*(affineArg u)^t.val).coeff i.val := by
    funext u
    rw [affineColumn_formula,finsetSum_coeff]
  rw [he]
  exact IsPoly.sum Finset.univ (fun t _ =>
    (isPolyRows_mul (isPolyRows_const (C (P t j))) (hp t.val)) i.val)

def affineGraph (P : CutMat) : Set (AffineParams×CutMat) :=
  {z | Represents (affineBasis P z.1) z.2 ∧ z.1 0≠0}

def affineFamily (P : CutMat) : Set CutMat :=
  (LinearMap.snd ℝ AffineParams CutMat) '' affineGraph P

theorem affineGraph_semi (P : CutMat) : Semi (fun z=>z∈affineGraph P) := by
  have hg := graph_semi (affineBasis_poly P)
  have hn : Semi (fun z : AffineParams×CutMat => z.1 0≠0) :=
    (semi_eq ((PMap.proj (0:Fin 2)).comp PMap.fst) (PMap.const (0:ℝ))).neg
  exact hg.and hn

theorem affineFamily_dim (P : CutMat) :
    Semi (fun Q=>Q∈affineFamily P) ∧ dimension (affineFamily P)≤2 := by
  refine ⟨semi_image (affineGraph_semi P) (PMap.linear (LinearMap.snd ℝ AffineParams CutMat)),?_⟩
  obtain ⟨Q,hQ⟩ := represents_exists (affineBasis P (![1,0]:AffineParams))
  have hn : (affineFamily P).Nonempty := ⟨Q,⟨((![1,0]:AffineParams),Q),⟨hQ,by simp⟩,rfl⟩⟩
  have hsub : affineFamily P⊆projectFamily (affineBasis P) := by
    rintro Q ⟨⟨u,R⟩,⟨hR,_⟩,rfl⟩
    exact ⟨(u,R),hR,rfl⟩
  exact (dim_mono hn hsub).trans (graph_dimension (affineBasis_poly P)).2

theorem cutRep_projector_columns {V : Space ℝ} {P : CutMat}
    (hV : CutRep V P) (ht : P.transpose=P) (hi : P*P=P) :
    V=spanPolys (fun j : Fin 17 => pack (P.col j)) := by
  have he : (fun i j : Fin 17 => (pack (P.col j)).coeff i.val)=P := by
    funext i j
    exact congrFun (coords_pack (P.col j)) i
  have hR : Represents (fun i j : Fin 17 => (pack (P.col j)).coeff i.val) P := by
    rw [he]
    exact ⟨ht,hi,1,by simp⟩
  have h := spanPolys_coords (fun j : Fin 17 => pack (P.col j)) (fun j=>pack_bound (P.col j)) P hR
  ext p
  exact (hV p).trans (h p).symm

theorem affineFamily_actual_space {V : Space ℝ} {P Q : CutMat}
    (hV : CutRep V P) (ht : P.transpose=P) (hi : P*P=P) (u : AffineParams)
    (hR : Represents (affineBasis P u) Q) :
    CutRep (V.map (affineLinear u)) Q := by
  rw [cutRep_projector_columns hV ht hi,spanPolys,Submodule.map_span,←Set.range_comp]
  change CutRep (spanPolys (affineColumn P u)) Q
  exact spanPolys_coords (affineColumn P u)
    (fun j=>affine_comp_cap u (pack_bound (P.col j))) Q hR

def finiteAffineFamily (T : Finset CutMat) : Set CutMat :=
  ⋃ P ∈ T,affineFamily P

/-- Exact finite-menu affine dimension bound in the 17-coordinate projector model,
including the nonzero dilation constraint. -/
theorem finiteAffineFamily_dim (T : Finset CutMat) :
    Semi (fun Q=>Q∈finiteAffineFamily T) ∧ dimension (finiteAffineFamily T)≤2 := by
  classical
  refine ⟨?_,dimension_biUnion_finset_le T affineFamily (fun P _=>(affineFamily_dim P).1)
    (fun P _=>(affineFamily_dim P).2)⟩
  unfold finiteAffineFamily
  induction T using Finset.induction_on with
  | empty => simpa using (Semi.const (E:=CutMat) False)
  | @insert P s hp ih =>
    rw [Finset.set_biUnion_insert]
    exact (affineFamily_dim P).1.or ih

theorem finiteAffineFamily_contains (T : Finset CutMat) (P : CutMat) (hP : P∈T)
    (V : Space ℝ) (hV : CutRep V P) (ht : P.transpose=P) (hi : P*P=P)
    (u : AffineParams) (hu : u 0≠0) :
    ∃ Q∈finiteAffineFamily T, CutRep (V.map (affineLinear u)) Q := by
  obtain ⟨Q,hQ⟩ := represents_exists (affineBasis P u)
  refine ⟨Q,?_,affineFamily_actual_space hV ht hi u hQ⟩
  simp only [finiteAffineFamily,Set.mem_iUnion]
  exact ⟨P,hP,⟨(u,Q),⟨hQ,hu⟩,rfl⟩⟩

theorem finiteAffineFamily_actual (T : Finset CutMat) (V : CutMat→Space ℝ)
    (hV : ∀ P∈T,CutRep (V P) P) (ht : ∀ P∈T,P.transpose=P) (hi : ∀ P∈T,P*P=P)
    {Q : CutMat} (hQ : Q∈finiteAffineFamily T) :
    ∃ P∈T,∃ u : AffineParams,u 0≠0 ∧ Function.Bijective (affineLinear u) ∧
       CutRep ((V P).map (affineLinear u)) Q := by
  simp only [finiteAffineFamily,Set.mem_iUnion] at hQ
  obtain ⟨P,hP,⟨⟨u,Q'⟩,⟨hR,hne⟩,heq⟩⟩ := hQ
  change Q'=Q at heq
  subst Q'
  exact ⟨P,hP,u,hne,affineLinear_bijective u hne,affineFamily_actual_space (hV P hP) (ht P hP) (hi P hP) u hR⟩

theorem finiteAffineFamily_realizable {A : Set CutMat} (T : Finset CutMat) (V : CutMat→Space ℝ)
    (b : ℕ) (hH : ∀ P∈T, FamilyHistory A b 4 (V P))
    (hV : ∀ P∈T,CutRep (V P) P) (ht : ∀ P∈T,P.transpose=P) (hi : ∀ P∈T,P*P=P)
    {Q : CutMat} (hQ : Q∈finiteAffineFamily T) :
    ∃ W : Space ℝ, FamilyHistory (finiteAffineFamily T) b 4 W ∧ CutRep W Q := by
  obtain ⟨P,hP,u,hu,_,hrep⟩ := finiteAffineFamily_actual T V hV ht hi hQ
  exact ⟨(V P).map (affineLinear u),affine_four_history u hu (hH P hP) le_rfl,hrep⟩

#print axioms finiteAffineFamily_realizable
#print axioms finiteAffineFamily_dim
#print axioms finiteAffineFamily_actual
end
end MF25.PrefixFreedom

