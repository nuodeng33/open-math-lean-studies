module
public import Ch4Geom.M032
public import DropUnion.CFiniteRecovery
public import Mathlib.Analysis.Convex.PathConnected

-- Source DropUnion.CHalfBoundaryExclusive
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem cHalfProj_not_drop (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    cHalfProj u v k a b τ∉Gr8Pi31 := by
  intro h
  obtain ⟨hp,hzero⟩ := (mem_Gr8Pi31_iff_matVec33_e32 _).mp h
  have hf := cHalfProj_fixes u v k a b τ 7
  have hsym : matTr33 (cHalfProj u v k a b τ)=cHalfProj u v k a b τ := by
    obtain ⟨F,hF,hEq⟩ := hp
    rw [←hEq]; exact projOfFrame_symm F
  have hdot := dot33_matVec33_symm hsym (cHalfG u v k a b τ 7) e32
  rw [hf,hzero,dot33_e32_right] at hdot
  have h0 : dot33 (cHalfG u v k a b τ 7) 0=0 := by simp [dot33]
  rw [h0] at hdot
  simp only [cHalfG,eq_self,ite_true] at hdot
  change (cHalfZ u v k a b τ).coeff 32=0 at hdot
  rw [(cHalfZ_cap_monic u v k a b τ).2] at hdot
  norm_num at hdot

/-- The bounded C edge is an actual C compactification point, outside D, and cannot
belong to either of the lower-pivot history closures. All actual membership and
ordinary degree-24/32 pivots are established independently. -/
theorem cHalfBoundary_exclusive (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    cHalfProj u v k a b 0∈OmegaC ∧ cHalfProj u v k a b 0∉Gr8Pi31 ∧
      cHalfProj u v k a b 0∉OmegaA ∧ cHalfProj u v k a b 0∉OmegaB :=
  ⟨cHalfProj_boundary_mem_OmegaC u v k a b,cHalfProj_not_drop u v k a b 0,
    lower_actualSpaces_closure_avoids_pivot .product24 .square16 (by decide) (cHalfProj_pivot u v k a b 0),
    lower_actualSpaces_closure_avoids_pivot .product24 .product20 (by decide) (cHalfProj_pivot u v k a b 0)⟩

#print axioms cHalfBoundary_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.CBoundaryAccess
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
abbrev CEdgeCoords := ℝ × ℝ × (ℝ × ℝ)
def cEdgeRetained (p : PrefixParams) : Set CEdgeCoords :=
  {z | 0<z.1 ∧ (cGuard1 p z.1 z.2.2.1 ≠ 0 ∨ cGuard2 p z.1 z.2.2.2 ≠ 0)}

def cEdgeUnshear (p : PrefixParams) (z : CEdgeCoords) : CEdgeCoords :=
  (z.1,z.2.1,(z.2.2.1-z.1*cCoord p (B0_cEdge p) 1,
    z.2.2.2-z.1*cCoord p (B0_cEdge p) 2))
theorem cEdgeUnshear_continuous (p : PrefixParams) : Continuous (cEdgeUnshear p) := by
  unfold cEdgeUnshear
  fun_prop

/-- The original two scalar zero-guard complement is path connected, via four open
coordinate half-planes, with no triangulation or dimension hypothesis. -/
theorem realPair_punctured_pathConnected : IsPathConnected ({0}ᶜ : Set (ℝ×ℝ)) := by
  let Xp : Set (ℝ×ℝ) := {x | 0<x.1}
  let Xm : Set (ℝ×ℝ) := {x | x.1<0}
  let Yp : Set (ℝ×ℝ) := {x | 0<x.2}
  let Ym : Set (ℝ×ℝ) := {x | x.2<0}
  have hxpc : Convex ℝ Xp := by
    intro x hx y hy a b ha hb hab
    change 0<x.1 at hx
    change 0<y.1 at hy
    change 0<a*x.1+b*y.1
    by_cases h : 0<a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have h' : 0<b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h' hy)
  have hxmc : Convex ℝ Xm := by
    intro x hx y hy a b ha hb hab
    change x.1<0 at hx
    change y.1<0 at hy
    change a*x.1+b*y.1<0
    by_cases h : 0<a
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx) (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
    · have h' : 0<b := by linarith
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx.le) (mul_neg_of_pos_of_neg h' hy)
  have hypc : Convex ℝ Yp := by
    intro x hx y hy a b ha hb hab
    change 0<x.2 at hx
    change 0<y.2 at hy
    change 0<a*x.2+b*y.2
    by_cases h : 0<a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have h' : 0<b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h' hy)
  have hymc : Convex ℝ Ym := by
    intro x hx y hy a b ha hb hab
    change x.2<0 at hx
    change y.2<0 at hy
    change a*x.2+b*y.2<0
    by_cases h : 0<a
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx) (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
    · have h' : 0<b := by linarith
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx.le) (mul_neg_of_pos_of_neg h' hy)
  have hpx : (1,1) ∈ Xp := by norm_num [Xp]
  have hpy : (1,1) ∈ Yp := by norm_num [Yp]
  have hmx : (-1,1) ∈ Xm := by norm_num [Xm]
  have hmy : (-1,1) ∈ Yp := by norm_num [Yp]
  have hnx : (1,-1) ∈ Xp := by norm_num [Xp]
  have hny : (1,-1) ∈ Ym := by norm_num [Ym]
  have hxps : Xp ⊆ ({0}ᶜ : Set (ℝ×ℝ)) := by
    intro x hx
    change x≠0
    rintro rfl
    norm_num [Xp] at hx
  have hxms : Xm ⊆ ({0}ᶜ : Set (ℝ×ℝ)) := by
    intro x hx
    change x≠0
    rintro rfl
    norm_num [Xm] at hx
  have hyps : Yp ⊆ ({0}ᶜ : Set (ℝ×ℝ)) := by
    intro x hx
    change x≠0
    rintro rfl
    norm_num [Yp] at hx
  have hyms : Ym ⊆ ({0}ᶜ : Set (ℝ×ℝ)) := by
    intro x hx
    change x≠0
    rintro rfl
    norm_num [Ym] at hx
  refine ⟨(1,1),hxps hpx,?_⟩
  intro z hz
  have hxp := hxpc.isPathConnected ⟨_,hpx⟩
  have hxm := hxmc.isPathConnected ⟨_,hmx⟩
  have hyp := hypc.isPathConnected ⟨_,hpy⟩
  have hym := hymc.isPathConnected ⟨_,hny⟩
  by_cases hx : 0<z.1
  · exact (hxp.joinedIn _ hpx _ hx).mono hxps
  by_cases hy : 0<z.2
  · exact (hyp.joinedIn _ hpy _ hy).mono hyps
  by_cases hx' : z.1<0
  · exact ((hyp.joinedIn _ hpy _ hmy).mono hyps).trans ((hxm.joinedIn _ hmx _ hx').mono hxms)
  have hy' : z.2<0 := by
    by_contra h
    exact hz (Prod.ext (by change z.1=0; linarith) (by change z.2=0; linarith))
  exact ((hxp.joinedIn _ hpx _ hnx).mono hxps).trans ((hym.joinedIn _ hny _ hy').mono hyms)

theorem cEdgeRetained_pathConnected (p : PrefixParams) : IsPathConnected (cEdgeRetained p) := by
  let D : Set CEdgeCoords := Set.Ioi 0 ×ˢ (Set.univ ×ˢ ({0}ᶜ : Set (ℝ × ℝ)))
  have hD : IsPathConnected D :=
    ((convex_Ioi (0:ℝ)).isPathConnected ⟨1,by norm_num⟩).prod
      (isPathConnected_univ.prod realPair_punctured_pathConnected)
  have hEq : cEdgeRetained p = cEdgeUnshear p '' D := by
    ext z
    rcases z with ⟨j,k,l,m⟩
    constructor
    · rintro ⟨hj,hg⟩
      refine ⟨(j,k,cGuard1 p j l,cGuard2 p j m),?_,?_⟩
      · refine ⟨hj,Set.mem_univ _,?_⟩
        change (cGuard1 p j l,cGuard2 p j m) ≠ 0
        intro h
        rcases hg with h1|h2
        · exact h1 (congrArg Prod.fst h)
        · exact h2 (congrArg Prod.snd h)
      · unfold cEdgeUnshear cGuard1 cGuard2
        simp
    · rintro ⟨⟨j',k',a,b⟩,⟨hj',_,hn⟩,he⟩
      change (a,b) ≠ 0 at hn
      have hjj := congrArg Prod.fst he
      have hll := congrArg (fun x : CEdgeCoords => x.2.2.1) he
      have hmm := congrArg (fun x : CEdgeCoords => x.2.2.2) he
      change j'=j at hjj
      change a-j'*cCoord p (B0_cEdge p) 1=l at hll
      change b-j'*cCoord p (B0_cEdge p) 2=m at hmm
      subst j'
      refine ⟨hj',?_⟩
      unfold cGuard1 cGuard2
      by_contra h
      push Not at h
      apply hn
      change j*cCoord p (B0_cEdge p) 1+l=0 ∧ j*cCoord p (B0_cEdge p) 2+m=0 at h
      exact Prod.ext (by change a=0; linarith [h.1]) (by change b=0; linarith [h.2])
  rw [hEq]
  exact hD.image (cEdgeUnshear_continuous p)

/-- All sufficiently small positive X-end parameters have the original C regular guards.
The chosen K is precisely H, not an artificial perturbation of the model. -/
theorem cEdge_Xend_retained (p : PrefixParams) {τ:ℝ}
    (ht : 0<τ) (hsmall : τ < (|cCoord p (B0_cEdge p) 2|+1)⁻¹) :
    (Real.sqrt τ,0,0,(Real.sqrt τ)⁻¹) ∈ cEdgeRetained p := by
  refine ⟨Real.sqrt_pos.2 ht,Or.inr ?_⟩
  unfold cGuard2
  let β := cCoord p (B0_cEdge p) 2
  change Real.sqrt τ*β+(Real.sqrt τ)⁻¹≠0
  have hs := Real.sqrt_pos.2 ht
  change τ < (|β|+1)⁻¹ at hsmall
  rw [←one_div] at hsmall
  have hmul := (lt_div_iff₀ (by positivity : 0 < |β|+1)).mp hsmall
  intro hh
  have hc : τ*β+1=0 := by
    have := congrArg (fun x:ℝ=> Real.sqrt τ*x) hh
    rw [mul_add,←mul_assoc,←pow_two,Real.sq_sqrt ht.le,
      mul_inv_cancel₀ hs.ne',mul_zero] at this
    exact this
  nlinarith [abs_nonneg β,neg_abs_le β, mul_le_mul_of_nonneg_left (neg_abs_le β) ht.le]

#print axioms cEdgeRetained_pathConnected
#print axioms cEdge_Xend_retained
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2
