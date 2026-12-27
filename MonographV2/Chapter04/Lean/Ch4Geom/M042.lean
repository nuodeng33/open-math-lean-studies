module
public import Ch4Geom.M027
public import Ch4Geom.M022
public import Ch4Geom.M023
public import Ch4Geom.M035
public import Ch4Geom.M040
public import Ch4Geom.M041
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic
public import DropUnion.CollarAndSurgery25
public import Mathlib.Analysis.Normed.Module.FiniteDimension

-- Source BDivisorClosedNormalize
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Compare the genuine raw normalized B space to the determinant-free
literal frame using the actual common six-prefix span and exact last
two original products, not inversion of D0. -/
theorem divisorFiniteProj_eq_norm (n:Fin 25→ℝ) (p:PrefixParams)
    (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (h0:n 0=0) (hp:centeredPrefixOfNorm n=p)
    (h6:nb n 6=genFiniteM p ρ a s x l)
    (h7:nb n 7=divisorFiniteZ p ρ a s x l u w) :
    divisorFiniteProj p ρ a s x l u w=normProj25 .product20 n := by
  let G:=divisorFiniteBasis p ρ a s x l u w
  let N:=normBasis25 .product20 n
  let S:=Submodule.span ℝ (Set.range G)
  let V:=Submodule.span ℝ (Set.range N)
  have hpre:firstBasisSpan8 N 6=firstBasisSpan8 G 6:=by
    rw [←normVecPrefix6_eq,divisorFinite_prefixSpan]
    unfold normVecPrefix6
    rw [centered_normPrefix_eq _ _ h0,hp]
  have hg:firstBasisSpan8 G 6≤S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩;exact Submodule.subset_span ⟨i,rfl⟩
  have hn:firstBasisSpan8 N 6≤V:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩;exact Submodule.subset_span ⟨i,rfl⟩
  have he6:N 6=G 6:=congrArg polyToE32 h6
  have he7:N 7=G 7:=congrArg polyToE32 h7
  have he:V=S:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hg (hpre ▸ (show N i∈firstBasisSpan8 N 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i;rw [he6];exact Submodule.subset_span ⟨6,rfl⟩
      have hh:i=7:=Fin.ext (by omega)
      subst i;rw [he7];exact Submodule.subset_span ⟨7,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hn (hpre.symm ▸ (show G i∈firstBasisSpan8 G 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i;rw [←he6];exact Submodule.subset_span ⟨6,rfl⟩
      have hh:i=7:=Fin.ext (by omega)
      subst i;rw [←he7];exact Submodule.subset_span ⟨7,rfl⟩
  have heP:divisorFiniteProj p ρ a s x l u w=normProj25 .product20 n:=by
    change projOfFrame (gramSchmidt8 G)=projOfFrame (gramSchmidt8 N)
    rw [←projOfSubspace8_eq_of_basis (divisorFiniteBasis_independent p ρ a s x l u w) rfl,
      ←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 n) rfl]
    exact congrArg projOfSubspace8 he.symm
  exact heP

/-- Every original centered finite B program belongs to the literal
polynomial parameterization, INCLUDING raw D0=0 inputs. This reverse
inclusion is used on arbitrary actual approximating sequences. -/
theorem divisorFiniteProj_norm_actual (n:Fin 25→ℝ) (h0:n 0=0):
    divisorFiniteProj (centeredPrefixOfNorm n) (centeredBRho n)
      (centeredT4 n+n 14) (centeredT2 n+n 13) (n 12)
      ![n 11,n 10,n 9] (centeredB_Ucoeff n) (centeredB_Wcoeff n)=normProj25 .product20 n := by
  apply divisorFiniteProj_eq_norm n _ _ _ _ _ _ _ _ h0 rfl
  · rw [centered_B_fifth_identity n h0]
    rfl
  · rw [centered_B_literal_Z n h0,centered_B_fifth_identity n h0]
    rfl

#print axioms divisorFiniteProj_eq_norm
#print axioms divisorFiniteProj_norm_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorClosedActual
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Realization of the exact literal polynomial family off D0. On the
divisor this is used only through continuity and actual closure. -/
theorem divisorFiniteProj_actual (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    divisorFiniteProj p ρ a s x l u w∈ActualSpacesB := by
  let k:=K_drop p (eplusPoly (l 0) (l 1) (l 2))
  let n:=finiteNormParams p ρ a (s-a*p.delta) (x-a*p.eps) k u w
  obtain ⟨h0,hp,hρ,hL,hψ,hU,hW⟩:=finiteNormParams_exact p hD ρ a (s-a*p.delta) (x-a*p.eps) k u w
  have hl:genSeamLcoords p 1 k=l:=genSeamK_injective p hD (by
    change K_drop p (genSeamL p 1 k)=k
    rw [genSeamK p hD,one_smul])
  have hL':centeredBL n=eplusPoly (l 0) (l 1) (l 2):=by
    rw [hL,genSeamL,hl]
  have hψ':centeredBPsi n=eplusPoly a s x:=by
    rw [hψ]
    unfold L0_drop eplusPoly
    simp only [map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have h6:nb n 6=genFiniteM p ρ a s x l:=by
    rw [centered_B_fifth_identity n h0,hp,hρ,hL',hψ']
    rfl
  have h7:nb n 7=divisorFiniteZ p ρ a s x l u w:=by
    rw [centered_B_literal_Z n h0,h6,hp,hU,hW]
    rfl
  have heP:=divisorFiniteProj_eq_norm n p ρ a s x l u w h0 hp h6 h7
  rw [heP,←orderedBOfNorm25_reparam n 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

#print axioms divisorFiniteProj_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorFiniteSmoothTransition
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

def divisorPrefixVector (a:Seam24) : Fin 8→ℝ := fun i=>a (Fin.castLE (by decide : 8≤24) i)

theorem divisorPrefixVector_exact (a:Seam24):prefixCoords (divisorPrefixVector a)=seam24Prefix a :=rfl

/-- Original literal divisor parameters to the regular finite K-chart.
This is polynomial, including at D0=0; its inverse is used only on
the two overlap sides D0≠0. -/
def divisorToFinite (a:Seam24) : BFinite24 :=
  let p:=seam24Prefix a
  (divisorPrefixVector a,
    ![a 8,a 9,a 10-a 9*p.delta,a 11-a 9*p.eps],
    K_drop p (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2)),
    seam24U a,seam24W a)

def finiteToDivisor (z:BFinite24) : Seam24 :=
  let p:=prefixCoords z.1
  seamPack z.1 (z.2.1 0) (z.2.1 1)
    (z.2.1 2+z.2.1 1*p.delta) (z.2.1 3+z.2.1 1*p.eps)
    (genSeamLcoords p 1 z.2.2.1) z.2.2.2.1 z.2.2.2.2

theorem divisorFiniteProj_norm_transition (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ a s x:ℝ) (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    divisorFiniteProj p ρ a s x l u w =
      normProj25 .product20
        (finiteNormParams p ρ a (s-a*p.delta) (x-a*p.eps)
          (K_drop p (eplusPoly (l 0) (l 1) (l 2))) u w) := by
  let k:=K_drop p (eplusPoly (l 0) (l 1) (l 2))
  let n:=finiteNormParams p ρ a (s-a*p.delta) (x-a*p.eps) k u w
  obtain ⟨h0,hp,hρ,hL,hψ,hU,hW⟩:=finiteNormParams_exact p hD ρ a (s-a*p.delta) (x-a*p.eps) k u w
  have hl:genSeamLcoords p 1 k=l:=genSeamK_injective p hD (by
    change K_drop p (genSeamL p 1 k)=k
    rw [genSeamK p hD,one_smul])
  have hL':centeredBL n=eplusPoly (l 0) (l 1) (l 2):=by
    rw [hL,genSeamL,hl]
  have hψ':centeredBPsi n=eplusPoly a s x:=by
    rw [hψ]
    unfold L0_drop eplusPoly
    simp only [map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have h6:nb n 6=genFiniteM p ρ a s x l:=by
    rw [centered_B_fifth_identity n h0,hp,hρ,hL',hψ']
    rfl
  have h7:nb n 7=divisorFiniteZ p ρ a s x l u w:=by
    rw [centered_B_literal_Z n h0,h6,hp,hU,hW]
    rfl
  exact divisorFiniteProj_eq_norm n p ρ a s x l u w h0 hp h6 h7

theorem divisorToFinite_actual (a:Seam24) (hD:(seam24Prefix a).D0_drop≠0):
    finite24Forward (divisorToFinite a)=divisor24Proj a := by
  unfold finite24Forward divisorToFinite bFixedPrefixProj bFixedPrefixParams divisor24Proj
  rw [divisorPrefixVector_exact]
  change normProj25 .product20 (finiteNormParams (seam24Prefix a) (a 8) (a 9)
    (a 10-a 9*(seam24Prefix a).delta) (a 11-a 9*(seam24Prefix a).eps)
    (K_drop (seam24Prefix a) (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))) (seam24U a) (seam24W a))=_
  exact (divisorFiniteProj_norm_transition _ hD _ _ _ _ _ _ _).symm

theorem divisorToFinite_smooth (a:Seam24) (n:WithTop ℕ∞):
    ContDiffAt ℝ n divisorToFinite a := by
  unfold divisorToFinite
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin 24=>ℝ) _).contDiffAt
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> simp [seam24Prefix,PrefixParams.delta,PrefixParams.eps] <;> fun_prop
    · apply ContDiffAt.prodMk
      · apply contDiffAt_pi.mpr
        intro i
        simp_rw [K_affine_exact,seamB0_eq]
        fin_cases i <;> simp [seamB0,J_mat,dotProduct,Fin.sum_univ_three,
          seam24Prefix,seam24V,PrefixParams.delta,PrefixParams.eps] <;> fun_prop
      · apply ContDiffAt.prodMk
        · apply contDiffAt_pi.mpr;intro i
          exact (contDiff_apply ℝ (fun _ : Fin 24=>ℝ) _).contDiffAt
        · apply contDiffAt_pi.mpr;intro i
          exact (contDiff_apply ℝ (fun _ : Fin 24=>ℝ) _).contDiffAt

theorem finiteToDivisor_smooth (z:BFinite24) (hD:(prefixCoords z.1).D0_drop≠0)
    (n:WithTop ℕ∞):ContDiffAt ℝ n finiteToDivisor z := by
  let g:BFinite24→Seam24:=fun t=>seamPack t.1 0 0 0 1 t.2.2.1 0 0
  have hg:ContDiffAt ℝ n g z:=seamPack_smooth contDiffAt_fst
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    (by fun_prop) contDiffAt_const contDiffAt_const
  have hDg:(seam24Prefix (g z)).D0_drop≠0:=by
    unfold g; rw [seamPack_prefix];exact hD
  have hl:ContDiffAt ℝ n (fun t:BFinite24=>genSeamLcoords (prefixCoords t.1) 1 t.2.2.1) z:=by
    have hh:=(seam24Lcoords_smooth (g z) hDg n).comp z hg
    apply hh.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t=>by
      change genSeamLcoords (seam24Prefix (g t)) ((g t) 11) (seam24V (g t))=
        genSeamLcoords (prefixCoords t.1) 1 t.2.2.1
      unfold g
      rw [seamPack_prefix,seamPack_v];rfl)
  unfold finiteToDivisor
  apply seamPack_smooth
  · exact contDiffAt_fst
  · fun_prop
  · fun_prop
  · unfold prefixCoords PrefixParams.delta;fun_prop
  · unfold prefixCoords PrefixParams.eps;fun_prop
  · exact hl
  · fun_prop
  · fun_prop

theorem finiteToDivisor_divisorToFinite (a:Seam24) (hD:(seam24Prefix a).D0_drop≠0):
    finiteToDivisor (divisorToFinite a)=a := by
  let p:=seam24Prefix a
  let k:=K_drop p (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))
  have hl:genSeamLcoords p 1 k=seam24V a:=genSeamK_injective p hD (by
    change K_drop p (genSeamL p 1 k)=k
    rw [genSeamK p hD,one_smul])
  unfold finiteToDivisor divisorToFinite
  rw [divisorPrefixVector_exact]
  change seamPack (divisorPrefixVector a) (a 8) (a 9)
    (a 10-a 9*p.delta+a 9*p.delta) (a 11-a 9*p.eps+a 9*p.eps)
    (genSeamLcoords p 1 k) (seam24U a) (seam24W a)=a
  rw [hl,sub_add_cancel,sub_add_cancel]
  funext i
  fin_cases i <;> rfl

theorem divisorToFinite_finiteToDivisor (z:BFinite24) (hD:(prefixCoords z.1).D0_drop≠0):
    divisorToFinite (finiteToDivisor z)=z := by
  let p:=prefixCoords z.1
  have hp:seam24Prefix (finiteToDivisor z)=p:=by unfold finiteToDivisor;rw [seamPack_prefix]
  have hv:seam24V (finiteToDivisor z)=genSeamLcoords p 1 z.2.2.1:=by unfold finiteToDivisor;rw [seamPack_v]
  have hu:seam24U (finiteToDivisor z)=z.2.2.2.1:=by unfold finiteToDivisor;rw [seamPack_u]
  have hw:seam24W (finiteToDivisor z)=z.2.2.2.2:=by unfold finiteToDivisor;rw [seamPack_w]
  have hk:K_drop p (eplusPoly (genSeamLcoords p 1 z.2.2.1 0)
      (genSeamLcoords p 1 z.2.2.1 1) (genSeamLcoords p 1 z.2.2.1 2))=z.2.2.1:=by
    change K_drop p (genSeamL p 1 z.2.2.1)=z.2.2.1
    rw [genSeamK p hD,one_smul]
  unfold divisorToFinite
  rw [hp,hv,hu,hw]
  dsimp only
  rw [hk]
  have hpre:divisorPrefixVector (finiteToDivisor z)=z.1:=by
    funext i;fin_cases i <;> rfl
  have hρ:(finiteToDivisor z) 8=z.2.1 0:=rfl
  have hc:(finiteToDivisor z) 9=z.2.1 1:=rfl
  have hs:(finiteToDivisor z) 10=z.2.1 2+z.2.1 1*p.delta:=rfl
  have hx:(finiteToDivisor z) 11=z.2.1 3+z.2.1 1*p.eps:=rfl
  rw [hpre,hρ,hc,hs,hx,add_sub_cancel_right,add_sub_cancel_right]
  have h4:(![z.2.1 0,z.2.1 1,z.2.1 2,z.2.1 3]:Fin 4→ℝ)=z.2.1:=by
    funext i;fin_cases i <;> rfl
  rw [h4]

#print axioms finiteToDivisor_smooth
#print axioms finiteToDivisor_divisorToFinite
#print axioms divisorToFinite_finiteToDivisor
#print axioms divisorToFinite_actual
#print axioms divisorToFinite_smooth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BTransitionCoordinatesActual
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def transPrefix (z:SeamTransitionSpace):Fin 8→ℝ:=
  ![transR z 1,transR z 2,transR z 3,transR z 4,transR z 5,transR z 6,transR z 7,transR z 8]
def transW (z:SeamTransitionSpace):Fin 4→ℝ:=
  ![transR z 12,transR z 13,transR z 14,transR z 15]
def transSeamUnpack (z:SeamTransitionSpace):ℝ×Seam24:=
  (transR z 0,seamPack (transPrefix z) (transR z 9) (transR z 10) (transR z 11)
    (transC z 0) (transV z) (transU z) (transW z))
def transSeamPack (a:ℝ×Seam24):SeamTransitionSpace
  | .inl (.inl i)=> (![a.1,a.2 0,a.2 1,a.2 2,a.2 3,a.2 4,a.2 5,a.2 6,a.2 7,
      a.2 8,a.2 9,a.2 10,a.2 20,a.2 21,a.2 22,a.2 23]:Fin 16→ℝ) i
  | .inl (.inr i)=> (![a.2 11,a.2 12,a.2 13,a.2 14]:Fin 4→ℝ) i
  | .inr i=>seam24U a.2 i

def transSeamLinear : SeamTransitionSpace ≃ₗ[ℝ] (ℝ×Seam24) where
  toFun:=transSeamUnpack
  invFun:=transSeamPack
  left_inv:=by
    intro z;funext i
    rcases i with (i|i)|i <;> fin_cases i <;> rfl
  right_inv:=by
    intro a;apply Prod.ext
    · rfl
    · funext i;fin_cases i <;> rfl
  map_add':=by
    intro a b;apply Prod.ext
    · rfl
    · funext i;fin_cases i <;> rfl
  map_smul':=by
    intro c a;apply Prod.ext
    · rfl
    · funext i;fin_cases i <;> rfl

def transSeamEquiv : SeamTransitionSpace ≃L[ℝ] (ℝ×Seam24):=
  transSeamLinear.toContinuousLinearEquiv

def transFiniteUnpack (z:SeamTransitionSpace):ℝ×BFinite24:=
  (transR z 0,transPrefix z,![transR z 9,transC z 0,transR z 10,transR z 11],
    transV z,transU z,transW z)
def transFinitePack (a:ℝ×BFinite24):SeamTransitionSpace
  | .inl (.inl i)=> (![a.1,a.2.1 0,a.2.1 1,a.2.1 2,a.2.1 3,a.2.1 4,a.2.1 5,a.2.1 6,a.2.1 7,
      a.2.2.1 0,a.2.2.1 2,a.2.2.1 3,
      a.2.2.2.2.2 0,a.2.2.2.2.2 1,a.2.2.2.2.2 2,a.2.2.2.2.2 3]:Fin 16→ℝ) i
  | .inl (.inr i)=> (![a.2.2.1 1,a.2.2.2.1 0,a.2.2.2.1 1,a.2.2.2.1 2]:Fin 4→ℝ) i
  | .inr i=>a.2.2.2.2.1 i

def transFiniteLinear : SeamTransitionSpace ≃ₗ[ℝ] (ℝ×BFinite24) where
  toFun:=transFiniteUnpack
  invFun:=transFinitePack
  left_inv:=by
    intro z;funext i
    rcases i with (i|i)|i <;> fin_cases i <;> rfl
  right_inv:=by
    intro a
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i;fin_cases i <;> rfl
      · apply Prod.ext
        · funext i;fin_cases i <;> rfl
        · apply Prod.ext
          · funext i;fin_cases i <;> rfl
          · apply Prod.ext
            · funext i;fin_cases i <;> rfl
            · funext i;fin_cases i <;> rfl
  map_add':=by
    intro a b
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i;fin_cases i <;> rfl
      · apply Prod.ext
        · funext i;fin_cases i <;> rfl
        · apply Prod.ext
          · funext i;fin_cases i <;> rfl
          · apply Prod.ext
            · funext i;fin_cases i <;> rfl
            · funext i;fin_cases i <;> rfl
  map_smul':=by
    intro c a
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i;fin_cases i <;> rfl
      · apply Prod.ext
        · funext i;fin_cases i <;> rfl
        · apply Prod.ext
          · funext i;fin_cases i <;> rfl
          · apply Prod.ext
            · funext i;fin_cases i <;> rfl
            · funext i;fin_cases i <;> rfl

def transFiniteEquiv : SeamTransitionSpace ≃L[ℝ] (ℝ×BFinite24):=
  transFiniteLinear.toContinuousLinearEquiv

/-- Both common full-transition coordinate orderings give the actual
physical projection, using exactly the original real linear coordinate
conversions. The same source basis is used on both sides. -/
theorem transSeamEquiv_physical (z:SeamTransitionSpace):
    seam25Proj (transSeamEquiv z)=seamTransitionPhysical z := by
  unfold seam25Proj seam24Proj seamTransitionPhysical
  change affineSpaceProj (-transR z 0) (genSeamProj
    (seam24Prefix (transSeamUnpack z).2) _ _ _ _ _ _ _)=_
  have hp:seam24Prefix (transSeamUnpack z).2=seam24Prefix (transEarlier z):=by
    unfold transSeamUnpack transEarlier transPrefix
    rw [seamPack_prefix,seamPack_prefix]
  rw [hp]
  rfl

theorem transFiniteEquiv_physical (z:SeamTransitionSpace):
    affineSpaceProj (-(transFiniteEquiv z).1) (finite24Forward (transFiniteEquiv z).2)=
      finiteTransitionPhysical z := by
  unfold finite24Forward finiteTransitionPhysical
  have hp:prefixCoords (transPrefix z)=seam24Prefix (transEarlier z):=by
    unfold transEarlier transPrefix
    rw [seamPack_prefix]
  change affineSpaceProj (-transR z 0) (bFixedPrefixProj (prefixCoords (transPrefix z)) _)=_
  rw [hp]
  rfl

#print axioms transSeamEquiv_physical
#print axioms transFiniteEquiv_physical
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source FlatZeroRelocation
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Flat-center modification of the explicit supported zero move. Unlike
the conical cutoff, this is an exact translation in the inner half-ball. -/
def flatZeroCut (y z : E) (r : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2*‖z-y‖/r))

def flatZeroRelocate (x y : E) (r : ℝ) (z : E) : E :=
  z + flatZeroCut y z r • (x-y)

theorem flatZeroRelocate_continuous (x y : E) (r : ℝ) :
    Continuous (flatZeroRelocate x y r) := by
  unfold flatZeroRelocate flatZeroCut
  exact continuous_id.add ((continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul
      (continuous_norm.comp (continuous_id.sub continuous_const))).div_const r)))).smul continuous_const)

theorem flatZeroRelocate_core (x y z : E) {r : ℝ} (hr : 0<r)
    (hz : ‖z-y‖≤r/2) : flatZeroRelocate x y r z=x+(z-y) := by
  have hh : 2*‖z-y‖/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  have ht : 1 ≤ 2-2*‖z-y‖/r := by linarith
  unfold flatZeroRelocate flatZeroCut
  rw [min_eq_left ht,max_eq_right (by norm_num),one_smul]
  abel

theorem flatZeroRelocate_boundary (x y z : E) {r : ℝ} (hr : 0<r)
    (hz : r≤‖z-y‖) : flatZeroRelocate x y r z=z := by
  have hh : 2≤2*‖z-y‖/r := (le_div_iff₀ hr).mpr (by linarith)
  have ht : min 1 (2-2*‖z-y‖/r)≤0 := (min_le_right _ _).trans (by linarith)
  simp [flatZeroRelocate,flatZeroCut,max_eq_left ht]

theorem flatZeroRelocate_map_ball (x y : E) {r : ℝ} (hr : 0<r)
    (hxy : ‖x-y‖<r/2) : MapsTo (flatZeroRelocate x y r) (closedBall y r) (closedBall y r) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz ⊢
  let t := flatZeroCut y z r
  have htn : 0≤t := le_max_left _ _
  have hc : 0≤2-2*‖z-y‖/r := by
    have hh : 2*‖z-y‖/r≤2 := (div_le_iff₀ hr).mpr (by linarith)
    linarith
  have ht : t≤2-2*‖z-y‖/r := max_le hc (min_le_right _ _)
  change ‖z+t • (x-y)-y‖≤r
  rw [show z+t • (x-y)-y=(z-y)+t • (x-y) by abel]
  calc ‖(z-y)+t • (x-y)‖ ≤ ‖z-y‖+‖t • (x-y)‖ := norm_add_le _ _
    _ = ‖z-y‖+t*‖x-y‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg htn]
    _ ≤ ‖z-y‖+t*(r/2) := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hxy.le htn)
    _ ≤ ‖z-y‖+(2-2*‖z-y‖/r)*(r/2) := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right ht (show 0≤r/2 by positivity))
    _ = r := by field_simp [hr.ne']; ring

theorem flatZeroRelocate_unique_preimage (x y z : E) {r : ℝ}
    (hr : 0<r) (hxy : ‖x-y‖<r/2) :
    flatZeroRelocate x y r z=x ↔ z=y := by
  constructor
  · intro h
    let t := flatZeroCut y z r
    have ht0 : 0≤t := le_max_left _ _
    have ht1 : t≤1 := max_le (by norm_num) (min_le_left _ _)
    change z+t • (x-y)=x at h
    have he : z-y=(1-t) • (x-y) := by
      calc z-y = (z+t • (x-y))-y-t • (x-y) := by abel
        _ = _ := by rw [h,sub_smul,one_smul]
    have hnorm := congrArg norm he
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hnorm
    have hz : ‖z-y‖≤r/2 := by
      calc ‖z-y‖=(1-t)*‖x-y‖ := hnorm
        _ ≤ ‖x-y‖ := mul_le_of_le_one_left (norm_nonneg (x-y)) (by linarith)
        _ ≤ r/2 := hxy.le
    have hcore := flatZeroRelocate_core x y z hr hz
    change flatZeroRelocate x y r z=x at h
    rw [hcore] at h
    exact sub_eq_zero.mp (add_left_cancel (h.trans (add_zero x).symm))
  · intro he
    subst z
    have hz : ‖y-y‖≤r/2 := by rw [sub_self,norm_zero]; positivity
    rw [flatZeroRelocate_core x y y hr hz,sub_self,add_zero]

/-- Actual local affine germ is preserved during the move, as well as all
outer boundary data and the complete zero set in the ball. -/
theorem relocate_linearized_chart_zero
    (x y : E) {r ε : ℝ} (hr : 0<r) (hxy : ‖x-y‖<r/2)
    (f : E→F) (hf : ContinuousOn f (closedBall y r))
    (hzeros : ∀ z∈closedBall y r, f z=0↔z=x)
    (L : E ≃L[ℝ] F) (hlin : ∀ u, ‖u‖≤ε→f (x+u)=L u) :
    ∃ g : E→F, ContinuousOn g (closedBall y r) ∧
      (∀ z,r≤‖z-y‖→g z=f z) ∧
      (∀ z∈closedBall y r,g z=0↔z=y) ∧
      (∀ z,‖z-y‖≤min (r/2) ε→g z=L (z-y)) := by
  let g:=f ∘ flatZeroRelocate x y r
  refine ⟨g,hf.comp (flatZeroRelocate_continuous x y r).continuousOn
    (flatZeroRelocate_map_ball x y hr hxy),?_,?_,?_⟩
  · intro z hz
    change f (flatZeroRelocate x y r z)=f z
    rw [flatZeroRelocate_boundary x y z hr hz]
  · intro z hz
    exact (hzeros _ (flatZeroRelocate_map_ball x y hr hxy hz)).trans
      (flatZeroRelocate_unique_preimage x y z hr hxy)
  · intro z hz
    change f (flatZeroRelocate x y r z)=L (z-y)
    rw [flatZeroRelocate_core x y z hr (hz.trans (min_le_left _ _))]
    exact hlin _ (hz.trans (min_le_right _ _))

#print axioms flatZeroRelocate_map_ball
#print axioms flatZeroRelocate_unique_preimage
#print axioms relocate_linearized_chart_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source ActualZeroRelocationFlatPatch
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

abbrev FlatActualUnionPoint := {P : Mat33 // P∈OmegaUnion}
abbrev FlatLocal25 := Fin 25→ℝ

/-- Exact affine-germ-preserving relocation in a genuine chart ball of the actual union. Here the
chart and its fibre trivialization must be constructed from the original
relative chart; the conclusion is an explicit modified physical section,
not existence of a global section from an assumed Euler class. -/
theorem relocate_actual_union_flat_patch
    (w : FlatActualUnionPoint→E32) (hw : Continuous w)
    (hperp : ∀ P,matVec33 P.val (w P)=0)
    (hD : ∀ P, P.val∈Gr8Pi31→w P=e32)
    (x y : FlatLocal25) {r ε : ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (P : FlatLocal25→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→FlatLocal25)
    (T : Set FlatActualUnionPoint) (hT : T=P '' closedBall y r) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈closedBall y r,ψ (P z)=z)
    (hboundary:∀ R∈frontier T, ‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (v : FlatLocal25→FlatLocal25) (hv : ContinuousOn v (closedBall y r))
    (hV : ∀ z∈closedBall y r,v z=0↔z=x)
    (L : FlatLocal25 ≃L[ℝ] FlatLocal25) (hlin:∀ u,‖u‖≤ε→v (x+u)=L u)
    (decode : FlatLocal25×FlatLocal25→E32)
    (hd : ContinuousOn decode {p | p.1∈closedBall y r})
    (hdp : ∀ z∈closedBall y r,∀ k,matVec33 (P z).val (decode (z,k))=0)
    (hdz : ∀ z∈closedBall y r,∀ k,decode (z,k)=0↔k=0)
    (he : ∀ z∈closedBall y r,decode (z,v z)=w (P z)) :
    ∃ w' : FlatActualUnionPoint→E32, Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R=0↔R=P y) ∧
      (∀ z,‖z-y‖≤min (r/2) ε→w' (P z)=decode (z,L (z-y))) := by
  classical
  obtain ⟨g,hg,hgb,hgz,hgLin⟩:=relocate_linearized_chart_zero x y hr hxy v hv hV L hlin
  have hm : MapsTo ψ T (closedBall y r) := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rwa [hleft z hz]
  have hright : ∀ R∈T,P (ψ R)=R := by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    rw [hleft z hz]
  let p : FlatActualUnionPoint→FlatLocal25×FlatLocal25 := fun R=>(ψ R,g (ψ R))
  let u : FlatActualUnionPoint→E32 := decode ∘ p
  have hu : ContinuousOn u T := hd.comp (hψ.prodMk (hg.comp hψ hm)) (fun R hR=>hm hR)
  have hfront : EqOn u w (frontier T) := by
    intro R hR
    have hRT : R∈T := by
      have h := frontier_subset_closure hR
      rwa [hclosed.closure_eq] at h
    change decode (ψ R,g (ψ R))=w R
    rw [hgb _ (hboundary R hR).symm.le,he _ (hm hRT),hright R hRT]
  let w' := T.piecewise u w
  have hw' : Continuous w' := by
    rw [←continuousOn_univ]
    apply ContinuousOn.piecewise
    · intro R hR; exact hfront hR.2
    · rw [hclosed.closure_eq]
      exact hu.mono inter_subset_right
    · exact hw.continuousOn
  refine ⟨w',hw',?_,?_,?_,?_,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
      change matVec33 R.val (decode (ψ R,g (ψ R)))=0
      exact (congrArg (fun Q:FlatActualUnionPoint =>
        matVec33 Q.val (decode (ψ R,g (ψ R)))) (hright R hR).symm).trans
        (hdp _ (hm hR) _)
    · simpa [w',piecewise_eq_of_notMem T u w hR] using hperp R
  · intro R hR
    have hn:R∉T := fun h=>hdrop R h hR
    rw [show w' R=w R from piecewise_eq_of_notMem T u w hn]
    exact hD R hR
  · intro R hR
    exact piecewise_eq_of_notMem T u w hR
  · intro R hR
    rw [show w' R=u R from piecewise_eq_of_mem T u w hR]
    change decode (ψ R,g (ψ R))=0↔R=P y
    rw [hdz _ (hm hR),hgz _ (hm hR)]
    constructor
    · intro h; rw [←hright R hR,h]
    · rintro rfl
      exact hleft y (by rw [mem_closedBall]; simp [hr.le])
  · intro z hz
    have hzball:z∈closedBall y r:=by
      rw [mem_closedBall,dist_eq_norm]
      exact (hz.trans (min_le_left _ _)).trans (by linarith)
    have hzT:P z∈T:=by rw [hT]; exact ⟨z,hzball,rfl⟩
    rw [show w' (P z)=u (P z) from piecewise_eq_of_mem T u w hzT]
    change decode (ψ (P z),g (ψ (P z)))=decode (z,L (z-y))
    rw [hleft z hzball,hgLin z hz]

#print axioms relocate_actual_union_flat_patch
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source ActualOpenChartUniformBall
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- A true relative open chart of the actual compactified union provides
the closed ball, relative frontier, isolation and degree-drop avoidance
for the physical flat move. G₀ is any open guard already verified at the
starting actual point (e.g. a nonzero pivot determinant). -/
theorem actual_open_chart_uniform_ball
    (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (P:FlatLocal25→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→FlatLocal25)
    (U:Set FlatLocal25) (V:Set FlatActualUnionPoint)
    (hU:IsOpen U) (hV:IsOpen V)
    (hP:ContinuousOn P U) (hψ:ContinuousOn ψ V)
    (hPV:MapsTo P U V)
    (hleft:∀ z∈U,ψ (P z)=z) (hright:∀ R∈V,P (ψ R)=R)
    (q:FlatLocal25) (hq:q∈U) (hqF:P q∉F)
    (hqdrop:(P q).val∉Gr8Pi31)
    (G₀:Set FlatActualUnionPoint) (hG₀:IsOpen G₀) (hqG₀:P q∈G₀):
    ∃ δ:ℝ,0<δ ∧ ∀ x∈ball q δ,∀ y∈ball q δ,
      ∃ r:ℝ,0<r ∧ ‖x-y‖<r/2 ∧ closedBall y r⊆U ∧
        ∃ T:Set FlatActualUnionPoint, T=P '' closedBall y r ∧ IsClosed T ∧
          ContinuousOn ψ T ∧
          (∀ z∈closedBall y r,ψ (P z)=z) ∧
          (∀ R∈frontier T,‖ψ R-y‖=r) ∧
          (∀ R∈T,R.val∉Gr8Pi31) ∧
          (∀ R∈T,R∈G₀) ∧
          (∀ z∈closedBall y r,P z∉F) := by
  classical
  let G:Set FlatActualUnionPoint := Fᶜ ∩
    (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀
  have hG:IsOpen G:=((hF.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtypeVal).isOpen_compl)).inter hG₀
  have hqG:P q∈G:=⟨⟨hqF,hqdrop⟩,hqG₀⟩
  let S:Set FlatLocal25:=U∩P ⁻¹' G
  have hS:IsOpen S:=hP.isOpen_inter_preimage hU hG
  obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp hS q (show q∈S from ⟨hq,hqG⟩)
  refine ⟨R/8,by positivity,?_⟩
  intro x hx y hy
  let r:=R/2
  have hr:0<r:=by dsimp [r]; positivity
  have hxy:‖x-y‖<r/2:=by
    rw [←dist_eq_norm]
    have h₁:=Metric.mem_ball.mp hx
    have h₂:=Metric.mem_ball.mp hy
    have ht:=dist_triangle x q y
    rw [dist_comm q y] at ht
    dsimp [r]
    linarith
  have hSB:closedBall y r⊆S:=by
    intro z hz
    apply hball
    have ht:=dist_triangle z y q
    have h:=Metric.mem_closedBall.mp hz
    have hy':=Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    dsimp [r] at h
    linarith
  have hUB:closedBall y r⊆U:=hSB.trans inter_subset_left
  let T:Set FlatActualUnionPoint:=P '' closedBall y r
  have hclosed:IsClosed T:=((isCompact_closedBall y r).image_of_continuousOn (hP.mono hUB)).isClosed
  have hTV:T⊆V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hPV (hUB hz)
  have hψT:ContinuousOn ψ T:=hψ.mono hTV
  have hbLeft:∀ z∈closedBall y r,ψ (P z)=z:=fun z hz=>hleft z (hUB hz)
  have hbBoundary:∀ A∈frontier T,‖ψ A-y‖=r:=by
    intro A hA
    have hAT:A∈T:=by
      have hh:=frontier_subset_closure hA
      rwa [hclosed.closure_eq] at hh
    obtain ⟨z,hz,hzA⟩:=hAT
    have hψz:ψ A=z:=by rw [←hzA,hbLeft z hz]
    have hle:‖ψ A-y‖≤r:=by rw [hψz,←dist_eq_norm];exact Metric.mem_closedBall.mp hz
    apply le_antisymm hle
    by_contra! hlt
    let I:Set FlatActualUnionPoint:=V∩ψ ⁻¹' ball y r
    have hI:IsOpen I:=hψ.isOpen_inter_preimage hV Metric.isOpen_ball
    have hAV:A∈V:=hzA ▸ hPV (hUB hz)
    have hAI:A∈I:=⟨hAV,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have hIT:I⊆T:=by
      intro B hB
      exact ⟨ψ B,Metric.ball_subset_closedBall hB.2,hright B hB.1⟩
    have hinter:A∈interior T:=(interior_maximal hIT hI) hAI
    exact hA.2 hinter
  have hdrop:∀ A∈T,A.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.1.2
  have hguard:∀ A∈T,A∈G₀:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.2
  have havoid:∀ z∈closedBall y r,P z∉F:=fun z hz=>(hSB hz).2.1.1
  exact ⟨r,hr,hxy,hUB,T,rfl,hclosed,hψT,hbLeft,hbBoundary,hdrop,hguard,havoid⟩

#print axioms actual_open_chart_uniform_ball
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
