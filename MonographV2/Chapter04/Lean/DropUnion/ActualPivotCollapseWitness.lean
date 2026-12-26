module
public import DropUnion.HigherActualRelation
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma normPrefixPoly6_cap12 (s : Rank32.Shape) (u : Fin 25 → ℝ) {v : ℝ[X]}
    (hv : v∈normPrefixPoly6 s u) : HasCap 12 v := by
  unfold normPrefixPoly6 at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,hi,rfl⟩
    apply hasCap_mono _ (normPolyBasis25_triangular s u i).1
    have h := (wirePolyBasis35_triangular s 0).1 (show i<6 from hi)
    cases s <;> fin_cases i <;> simp_all [wirePivotDeg]
  | zero => exact hasCap_zero _
  | add x y hx hy ihx ihy => exact hasCap_add ihx ihy
  | smul a x hx ih => exact hasCap_smul _ ih

lemma normPoly32 (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    (normPolyBasis25 s u 7).coeff 32=1 := by
  cases s <;> exact (normPolyBasis25_triangular _ u 7).2

lemma normPolyFifth32_zero (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    (normPolyBasis25 s u 6).coeff 32=0 := normBasis25_zero32 s u 6 (by decide)

/-- Exact vector-to-polynomial recovery of the original readout, keeping the two last
gate coefficients and the original prefix polynomial separate. -/
theorem norm_range_representation (s : Rank32.Shape) (u : Fin 25 → ℝ) {x : E32}
    (hx : x∈subspaceOfProj (normProj25 s u)) :
    ∃ v∈normPrefixPoly6 s u,∃ c d : ℝ,
      x=polyToE32 (v+C c*normPolyBasis25 s u 6+C d*normPolyBasis25 s u 7) ∧
      d=x (Fin.last 32) := by
  rw [←normProj25_span_basis s u] at hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  let v := ∑ i : Fin 6,a i.castSucc.castSucc • normPolyBasis25 s u i.castSucc.castSucc
  have hv : v∈normPrefixPoly6 s u := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (np_mem s u i.castSucc.castSucc (by exact i.isLt))
  have he : (∑ i:Fin 8,a i • normPolyBasis25 s u i)=v+a 6 • normPolyBasis25 s u 6+a 7 • normPolyBasis25 s u 7 := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    rfl
  have hvec : x=polyToE32 (v+C (a 6)*normPolyBasis25 s u 6+C (a 7)*normPolyBasis25 s u 7) := by
    rw [←poly_smul,←poly_smul,←he,map_sum]
    simpa only [map_smul, normBasis25] using ha.symm
  refine ⟨v,hv,a 6,a 7,hvec,?_⟩
  rw [hvec]
  change a 7=(v+C (a 6)*normPolyBasis25 s u 6+C (a 7)*normPolyBasis25 s u 7).coeff 32
  rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    normPoly32,normPolyFifth32_zero,normPrefixPoly6_cap12 s u hv 32 (by decide),mul_zero,zero_add,mul_one,zero_add]

lemma highPartner_monic_cap (s : Rank32.Shape) (u : Fin 25 → ℝ) (hs : s≠.square16) :
    HasCap (32-wirePivotDeg s 6) (highPartner s u) ∧
      (highPartner s u).coeff (32-wirePivotDeg s 6)=1 := by
  have hlow : ∀ a b c,HasCap 4 (normLower3 s u a b c) := by
    intro a b c
    unfold normLower3 normX normS normQ
    refine hasCap_add (hasCap_add (hasCap_mono ?_ (hasCap_C_mul _ (normPolyBasis25_triangular s u 1).1))
      (hasCap_mono ?_ (hasCap_C_mul _ (normPolyBasis25_triangular s u 2).1)))
      (hasCap_mono ?_ (hasCap_C_mul _ (normPolyBasis25_triangular s u 3).1))
    all_goals cases s <;> decide
  cases s
  · exact (hs rfl).elim
  · change HasCap 12 (normT .product20 u+normLower3 .product20 u (u 16) (u 17) (u 18)+C (u 19)*normH .product20 u) ∧ _
    have hTcap : HasCap 12 (normT .product20 u) := (normPolyBasis25_triangular .product20 u 5).1
    have hHcap : HasCap 8 (normH .product20 u) := (normPolyBasis25_triangular .product20 u 4).1
    refine ⟨hasCap_add (hasCap_add hTcap
      (hasCap_mono (by decide) (hlow _ _ _))) (hasCap_mono (by decide) (hasCap_C_mul _ hHcap)),?_⟩
    change (normT .product20 u+normLower3 .product20 u (u 16) (u 17) (u 18)+C (u 19)*normH .product20 u).coeff 12=1
    rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,hlow _ _ _ 12 (by decide)]
    change (normPolyBasis25 .product20 u 5).coeff 12+0+u 19*(normPolyBasis25 .product20 u 4).coeff 12=1
    have ht12 : (normPolyBasis25 .product20 u 5).coeff 12=1 := (normPolyBasis25_triangular .product20 u 5).2
    have hh12 : (normPolyBasis25 .product20 u 4).coeff 12=0 := hHcap 12 (by decide)
    rw [ht12,hh12]
    ring
  · change HasCap 8 (normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)) ∧ _
    have hHcap : HasCap 8 (normH .product24 u) := (normPolyBasis25_triangular .product24 u 4).1
    refine ⟨hasCap_add hHcap (hasCap_mono (by decide) (hlow _ _ _)),?_⟩
    change (normH .product24 u+normLower3 .product24 u (u 17) (u 18) (u 19)).coeff 8=1
    rw [Polynomial.coeff_add,hlow _ _ _ 8 (by decide)]
    rw [add_zero]
    exact (normPolyBasis25_triangular .product24 u 4).2

/-- The actual collapse identity for a higher history, with M' and Y selected
canonically by any center chart. They have the required prescribed finite coefficient
vectors, Y monic degree32, the higher fifth coefficient nonzero, and actual partner
degree 32-z. -/
theorem actual_pivot_collapse_witness (s t : Rank32.Shape) (u : Fin 25 → ℝ)
    (ht : t≠.square16) (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det≠0) :
    ∃ M Y : ℝ[X],
      polyToE32 M=pivotReadBasis8 (shapePiv8 s) (normProj25 t u) 6 ∧
      polyToE32 Y=pivotReadBasis8 (shapePiv8 s) (normProj25 t u) 7 ∧
      HasCap (wirePivotDeg t 6) M ∧ HasCap 32 Y ∧
      M.coeff (wirePivotDeg t 6)≠0 ∧ Y.coeff 32=1 ∧
      C (M.coeff (wirePivotDeg t 6))*Y-M*highPartner t u∈normPrefixProd6 t u := by
  let P := normProj25 t u
  let B := pivotReadBasis8 (shapePiv8 s) P
  have hp := (normProj25_frame_fixes t u).1
  have hb : ∀ i, B i∈subspaceOfProj P := by
    intro i; rw [mem_subspaceOfProj_iff]; exact pivotReadBasis8_fixes _ hp i
  obtain ⟨v,hv,c,d,hM,hdM⟩ := norm_range_representation t u (hb 6)
  obtain ⟨w,hw,b,a,hY,hdY⟩ := norm_range_representation t u (hb 7)
  have h032 : B 6 (Fin.last 32)=0 := by
    dsimp only [B,P]; rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]; norm_num
  have h132 : B 7 (Fin.last 32)=1 := by
    dsimp only [B,P]; rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]; norm_num
  rw [h032] at hdM
  rw [h132] at hdY
  subst d; subst a
  simp only [map_zero,zero_mul,add_zero] at hM
  simp only [map_one,one_mul] at hY
  let M := C c*normPolyBasis25 t u 6+v
  let Y := normPolyBasis25 t u 7+w+C b*normPolyBasis25 t u 6
  have hMv : polyToE32 M=B 6 := by rw [hM]; congr 1; unfold M; ring
  have hYv : polyToE32 Y=B 7 := by rw [hY]; congr 1; unfold Y; ring
  have hz : 12<wirePivotDeg t 6 := by cases t <;> decide
  have hMc : M.coeff (wirePivotDeg t 6)=c := by
    unfold M
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,(normPolyBasis25_triangular t u 6).2,
      normPrefixPoly6_cap12 t u hv _ hz,mul_one,add_zero]
  have hcn : c≠0 := by
    have h := actual_high_fifth_coeff_nonzero s t u hd
    change B 6 (shapePiv8 t 6)≠0 at h
    rw [←hMv] at h
    change M.coeff (wirePivotDeg t 6)≠0 at h
    rwa [hMc] at h
  refine ⟨M,Y,hMv,hYv,hasCap_add (hasCap_C_mul _ (normPolyBasis25_triangular t u 6).1)
    (hasCap_mono (Nat.le_of_lt hz) (normPrefixPoly6_cap12 t u hv)),?_ ,?_,?_,?_⟩
  · exact hasCap_add (hasCap_add (hasCap_mono ((wirePolyBasis35_triangular t 0).2.1 7)
      (normPolyBasis25_triangular t u 7).1) (hasCap_mono (by decide) (normPrefixPoly6_cap12 t u hw)))
      (hasCap_mono ((wirePolyBasis35_triangular t 0).2.1 6) (hasCap_C_mul _ (normPolyBasis25_triangular t u 6).1))
  · rw [hMc]; exact hcn
  · unfold Y
    rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,normPoly32,normPolyFifth32_zero,
      normPrefixPoly6_cap12 t u hw 32 (by decide),mul_zero,add_zero,add_zero]
  · rw [hMc]
    exact higher_last_product_relation t u ht hv hw

#print axioms norm_range_representation
#print axioms highPartner_monic_cap
#print axioms actual_pivot_collapse_witness
end
end MultiplicationBudget.DropUnion
