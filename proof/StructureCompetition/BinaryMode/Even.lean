module

public import StructureCompetition.BinaryMode.Frames

/-! Explicit skew isometry of each even-dimensional space and its rectangular restrictions. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n d : ℕ}

abbrev Doubled (d : ℕ) := Pair (Vec d) (Vec d)

def quarterTurn (d : ℕ) : Doubled d →ₗᵢ[ℝ] Doubled d where
  toFun v := WithLp.toLp 2 (-v.snd,v.fst)
  map_add' x y := by
    rw [←WithLp.toLp_add]
    apply congrArg (WithLp.toLp 2)
    simp [Prod.mk_add_mk,add_comm]
  map_smul' c x := by
    change WithLp.toLp 2 (-(c • x).snd, (c • x).fst) =
      c • WithLp.toLp 2 (-x.snd,x.fst)
    rw [←WithLp.toLp_smul]
    apply congrArg (WithLp.toLp 2)
    simp [Prod.smul_mk]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

theorem quarterTurn_orthogonal (v : Doubled d) : ⟪v,quarterTurn d v⟫=0 := by
  change ⟪v.fst,-v.snd⟫ + ⟪v.snd,v.fst⟫ = 0
  rw [inner_neg_right,real_inner_comm v.snd v.fst,neg_add_cancel]

def doubleIso (h : n=d+d) : Vec n ≃ₗᵢ[ℝ] Doubled d :=
  isoOfDim (by rw [finrank_vec,dim_pair,finrank_vec]; exact h)

def complexStructure (h : n=d+d) : Vec n →ₗᵢ[ℝ] Vec n :=
  let e := doubleIso h
  e.symm.toLinearIsometry.comp ((quarterTurn d).comp e.toLinearIsometry)

theorem complexStructure_orthogonal (h : n=d+d) (v : Vec n) :
    ⟪v,complexStructure h v⟫=0 := by
  let e := doubleIso h
  change ⟪v,e.symm (quarterTurn d (e v))⟫=0
  rw [←e.inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  exact quarterTurn_orthogonal _

theorem rectangular_orthogonal {k : ℕ} (hin : n≤k) (hout : k≤m) (he : Even k) :
    ∃ T : Tensor m n, OrthogonalMultiplication T := by
  obtain ⟨d,hd⟩ := he
  let i := includeVec hin
  let j := includeVec hout
  refine ⟨_,combine_orthogonal (j.comp i) (j.comp ((complexStructure hd).comp i)) ?_⟩
  intro x
  change ⟪j (i x), j (complexStructure hd (i x))⟫=0
  rw [j.inner_map_map]
  exact complexStructure_orthogonal _ _

theorem ordinary_orthogonal (h : n≤m) (he : ¬(m=n ∧ Odd n)) :
    ∃ T : Tensor m n, OrthogonalMultiplication T := by
  rcases Nat.even_or_odd n with hn | hn
  · exact rectangular_orthogonal (le_refl n) h hn
  have ht : n<m := lt_of_le_of_ne h (fun h' => he ⟨h'.symm,hn⟩)
  exact rectangular_orthogonal (Nat.le_succ n) ht hn.add_one

end
end StructureCompetition.BinaryMode
