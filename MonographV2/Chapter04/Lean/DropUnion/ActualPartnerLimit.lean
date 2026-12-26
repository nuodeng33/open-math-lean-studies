module
public import DropUnion.ActualPivotCollapseWitness
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open StructureCompetition.SemiGeometry StructureCompetition.RealProjection
noncomputable section

def vecCap (d:ℕ) (x:E32) : Prop := ∀ i : Fin 33,d < i.val → x i=0

lemma vecCap_polyToE32 {d : ℕ} {p : ℝ[X]} (h : HasCap d p) : vecCap d (polyToE32 p) :=
  fun i hi => h i.val hi

lemma vecCap_smul (a : ℝ) {d : ℕ} {x:E32} (h : vecCap d x) :
    vecCap d (a • x) := by intro i hi; simp [Pi.smul_apply,h i hi]

lemma vecCap_closed (d:ℕ) : IsClosed {x:E32 | vecCap d x} := by
  have he : {x:E32 | vecCap d x} = ⋂ (i : Fin 33), ⋂ (_ : d < i.val), {x : E32|x i=0} := by
    ext x; simp [vecCap]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

lemma normBasis25_prefix_const_zero (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 8)
    (hi : 0 < i.val) (hj : i.val < 6) : (normPolyBasis25 s u i).coeff 0=0 := by
  cases s <;> fin_cases i <;> simp [normPolyBasis25,Polynomial.coeff_zero_eq_eval_zero] <;> norm_num at hi

lemma normLower3_const_zero (s : Rank32.Shape) (u : Fin 25 → ℝ) (a b c : ℝ) :
    (normLower3 s u a b c).coeff 0=0 := by
  unfold normLower3 normX normS normQ
  rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    normBasis25_prefix_const_zero s u 1 (by decide) (by decide),
    normBasis25_prefix_const_zero s u 2 (by decide) (by decide),
    normBasis25_prefix_const_zero s u 3 (by decide) (by decide)]
  ring

lemma highPartner_const_zero (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    (highPartner s u).coeff 0=0 := by
  cases s
  · exact Polynomial.coeff_zero _
  · unfold highPartner normT normH
    rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      normBasis25_prefix_const_zero _ u 5 (by decide) (by decide),
      normLower3_const_zero,normBasis25_prefix_const_zero _ u 4 (by decide) (by decide)]
    ring
  · unfold highPartner normH
    rw [Polynomial.coeff_add,normBasis25_prefix_const_zero _ u 4 (by decide) (by decide),normLower3_const_zero,zero_add]

lemma highPartner_fixes (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    matVec33 (normProj25 s u) (polyToE32 (highPartner s u))=polyToE32 (highPartner s u) := by
  have hmapGen : ∀ v∈normPrefixPoly6 s u,polyToE32 v∈Submodule.span ℝ (Set.range (normBasis25 s u)) := by
    intro v hv
    unfold normPrefixPoly6 at hv
    induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i,hi,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul a x hx ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  have hmap := hmapGen _ (highPartner_mem s u)
  rwa [normProj25_span_basis s u,mem_subspaceOfProj_iff] at hmap

lemma projector_fixed_limit {α : Type*} {f : Filter α} [NeBot f] {P : α → Mat33}
    {x : α → E32} {P0 : Mat33} {x0 : E32}
    (hP : Tendsto P f (𝓝 P0)) (hx : Tendsto x f (𝓝 x0))
    (hfix : ∀ᶠ a in f, matVec33 (P a) (x a)=x a) : matVec33 P0 x0=x0 := by
  have h := (pmap_continuous pmap_matVec33).continuousAt.tendsto.comp (hP.prodMk_nhds hx)
  exact tendsto_nhds_unique (h.congr' hfix) hx

/-- Low-degree fixed vectors in an actual ordinary center are exactly vectors in the
first canonical prefix. -/
theorem lowFixed_mem_prefix (s : Rank32.Shape) (u : Fin 25 → ℝ) {x : E32}
    (hx : matVec33 (normProj25 s u) x=x) (r d : ℕ) (hr : r≤6)
    (hcap : vecCap d x)
    (hcut : ∀ i:Fin 8,r ≤ i.val → d < wirePivotDeg s i) :
    x∈firstBasisSpan8 (normBasis25 s u) r := by
  have hdet := actual_norm_pivot_det s u
  have hspan := actual_common_prefix_recovery s s u hr hdet
  rw [hspan,pivotReadBasis8_reconstruct _ (normProj25_frame_fixes s u).1 hdet hx]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  · have hz : x (shapePiv8 s i)=0 := hcap _ (hcut i (by omega))
    rw [hz,zero_smul]; exact Submodule.zero_mem _

/-- True normalized high-history partner subsequential limits remain in the correct
original center prefix and retain zero constant. The scale can be arbitrary (including
normalization by the Euclidean norm used in pivot_collapse_exclusion). -/
theorem actual_partner_limit (s t : Rank32.Shape) (u0 : Fin 25 → ℝ) (ht : t≠.square16)
    {α : Type*} {f : Filter α} [NeBot f] (u : α → Fin 25 → ℝ) (a : α → ℝ) (x0 : E32)
    (hP : Tendsto (fun i=>normProj25 t (u i)) f (𝓝 (normProj25 s u0)))
    (hx : Tendsto (fun i=>a i • polyToE32 (highPartner t (u i))) f (𝓝 x0)) :
    x0 (0:Fin 33)=0 ∧
    x0∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) := by
  let x := fun i=>a i • polyToE32 (highPartner t (u i))
  have hconst : ∀ i, x i 0=0 := by
    intro i; change a i*(highPartner t (u i)).coeff 0=0
    rw [highPartner_const_zero,mul_zero]
  have hconst' : x0 0=0 := by
    have h := (continuous_apply (0:Fin 33)).continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique h ((tendsto_congr' (Eventually.of_forall hconst)).mpr tendsto_const_nhds)
  refine ⟨hconst',?_⟩
  have hfix : ∀ i, matVec33 (normProj25 t (u i)) (x i)=x i := by
    intro i
    change matVec33Lin (normProj25 t (u i)) (a i • polyToE32 (highPartner t (u i)))=x i
    rw [map_smul]; exact congrArg (fun v=>a i • v) (highPartner_fixes t (u i))
  have hfix0 := projector_fixed_limit hP hx (Eventually.of_forall hfix)
  let d := 32-wirePivotDeg t 6
  have hcap : vecCap d x0 := (vecCap_closed d).mem_of_tendsto hx (Eventually.of_forall fun i=>
    vecCap_smul (a i) (vecCap_polyToE32 (highPartner_monic_cap t (u i) ht).1))
  cases t
  · exact (ht rfl).elim
  · change x0∈firstBasisSpan8 (normBasis25 s u0) 6
    apply lowFixed_mem_prefix s u0 hfix0 6 12 (by decide) hcap
    intro i hi
    cases s <;> fin_cases i <;> simp_all [wirePivotDeg]
  · change x0∈firstBasisSpan8 (normBasis25 s u0) 5
    apply lowFixed_mem_prefix s u0 hfix0 5 8 (by decide) hcap
    intro i hi
    cases s <;> fin_cases i <;> simp_all [wirePivotDeg]

#print axioms actual_partner_limit
end
end MultiplicationBudget.DropUnion
