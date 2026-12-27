module

public import LogRank.BooleanCrossing

/-! A cut of the full column space specifies a complementary
annihilator in the row space. Its definition depends only on the
chosen subspace. The rank budget is split between the two cuts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Finset Module
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {f : X → Y → Bool} {U W : Space X}

def coords (U : Space X) := U.subtype ∘ finBasis ℝ U

theorem coords_span (U : Space X) : family (coords U) = U := basis_span U

theorem expand_coord (U : Space X) (w : U) (x : X) :
    ∑ i, coords U i x * (finBasis ℝ U).repr w i = w.val x := by
  have hh := congrArg (fun v : U => v.val x) ((finBasis ℝ U).sum_repr w)
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans hh

def ann (U : Space X) : Space X := LinearMap.ker (Matrix.of (coords U)).mulVecLin

def cut (f : X → Y → Bool) (U : Space X) : Space Y :=
  (ann U).map (bitMatrix f)ᵀ.mulVecLin

theorem ann_dimension (U : Space X) : dim U + dim (ann U) = Fintype.card X := by
  have h := (Matrix.of (coords U)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,← finrank_span_range_row,finrank_pi] at h
  change dim (family (coords U)) + dim (ann U) = _ at h
  rwa [coords_span] at h

omit [Fintype Y] in
theorem cut_le (f : X → Y → Bool) (U : Space X) :
    cut f U ≤ columns (Function.swap f) := by
  change _ ≤ Submodule.span ℝ (Set.range (bitMatrix f)ᵀ.col)
  rw [← range_mulVecLin]
  rintro _ ⟨u,_,rfl⟩
  exact ⟨u,rfl⟩

theorem cut_lower (f : X → Y → Bool) (U : Space X) :
    (bitMatrix f).rank ≤ dim U + dim (cut f U) := by
  let L := (bitMatrix f)ᵀ.mulVecLin
  have h := (L.domRestrict (ann U)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  change dim (cut f U) + dim (ann U ⊓ L.ker) = dim (ann U) at h
  have hb : (bitMatrix f).rank + dim L.ker = Fintype.card X := by
    have h' := L.finrank_range_add_finrank_ker
    unfold L at h'
    rw [finrank_range_mulVecLin,rank_transpose,finrank_pi] at h'
    exact h'
  have hc := ProductGrowth.mono (inf_le_right : ann U ⊓ L.ker ≤ L.ker)
  have ha := ann_dimension U
  omega

omit [Fintype Y] in
theorem split (h : U ⊔ W = columns f) :
    ∃ (a : Fin (finrank ℝ U) → Y → ℝ) (b : Fin (finrank ℝ W) → Y → ℝ),
       ∀ x y, bitMatrix f x y = blend (coords U) a x y + blend (coords W) b x y := by
  have hel (y : Y) : ∃ u : U, ∃ v : W, u.val + v.val = (bitMatrix f).col y := by
    have hm : (bitMatrix f).col y ∈ U ⊔ W := by
      rw [h]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,he⟩
  choose u v he using hel
  refine ⟨fun i y => (finBasis ℝ U).repr (u y) i,
    fun j y => (finBasis ℝ W).repr (v y) j,fun x y => ?_⟩
  exact (congrFun (he y) x).symm.trans (congrArg₂ (· + ·)
    (expand_coord _ _ _).symm (expand_coord _ _ _).symm)

omit [Fintype Y] in
theorem pair_eval (u : I → X → ℝ) (a : I → Y → ℝ) (y : Y) (z : X → ℝ) :
    (fun x => blend u a x y) ⬝ᵥ z = ∑ i, (u i ⬝ᵥ z) * a i y := by
  simp only [dotProduct,blend,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

omit [Fintype Y] in
theorem cut_contained (a : Fin (finrank ℝ U) → Y → ℝ) (b : J → Y → ℝ)
    (v : J → X → ℝ)
    (hf : ∀ x y, bitMatrix f x y = blend (coords U) a x y + blend v b x y) :
    cut f U ≤ family b := by
  rintro _ ⟨z,hz,rfl⟩
  have ha (i) : coords U i ⬝ᵥ z = 0 := congrFun (LinearMap.mem_ker.mp hz) i
  have hm : (bitMatrix f)ᵀ.mulVecLin z = ∑ j, (v j ⬝ᵥ z) • b j := by
    funext y
    change (fun x => bitMatrix f x y) ⬝ᵥ z = _
    rw [show (fun x => bitMatrix f x y) = (fun x => blend (coords U) a x y) +
      (fun x => blend v b x y) from funext (fun x => hf x y),add_dotProduct,pair_eval,pair_eval]
    simp [ha,Finset.sum_apply]
  rw [hm]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

omit [Fintype X] [Fintype Y] in
theorem opposite_span (u : I → X → ℝ) (a : I → Y → ℝ) (v : J → X → ℝ)
    (b : J → Y → ℝ)
    (hf : ∀ x y, bitMatrix f x y = blend u a x y + blend v b x y) :
    columns (Function.swap f) ≤ family a ⊔ family b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,blend_mem a u x,_,blend_mem b v x,?_⟩
  funext y
  change blend a u y x + blend b v y x = bitMatrix f x y
  rw [hf]
  simp [blend,mul_comm]

theorem budget_cut (f : X → Y → Bool) (hU : U ≤ columns f) :
    dim U + dim (cut f U) = (bitMatrix f).rank ∧
      crossing (columns f) U + crossing (columns (Function.swap f)) (cut f U)
        ≤ dim U * dim (cut f U) := by
  obtain ⟨W,hW,hk⟩ := difference hU
  obtain ⟨a,b,he⟩ := split hW
  have hl := cut_contained a b (coords W) he
  have ha : dim (family a) ≤ dim U :=
    (finrank_range_le_card a).trans (Fintype.card_fin _).le
  have hb : dim (family b) ≤ dim W :=
    (finrank_range_le_card b).trans (Fintype.card_fin _).le
  have hm := ProductGrowth.mono hl
  have hn := cut_lower f U
  rw [dim_columns] at hk
  have hcut : cut f U = family b :=
    Submodule.eq_of_le_of_finrank_le hl (by change dim (family b) ≤ dim (cut f U); omega)
  have ho : columns (Function.swap f) = family a ⊔ family b := by
    apply Submodule.eq_of_le_of_finrank_le (opposite_span _ _ _ _ he)
    change dim _ ≤ dim _
    rw [dim_columns,swap_rank]
    exact (dim_sup _ _).trans ((Nat.add_le_add ha hb).trans_eq hk)
  have ht := crossing_bound _ _ _ _ he
  rw [coords_span,coords_span,hW,← ho,← hcut,Fintype.card_fin,Fintype.card_fin] at ht
  have hs : dim (cut f U) = dim W := by omega
  rw [hs]
  exact ⟨hk,ht⟩

end LogRank.Paired
