module

public import LogRank.PairedSampleStart
public import LogRank.RealMenuDet
public import LogRank.ShiftPolynomial

/-! Use an actual nonsingular minor to compare the field rank to the ordinary real rank of an integral table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable {K : Type} [Field K] [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem columns (M : Matrix X Y K) :
    ∃ c : Fin M.rank ↪ Y, LinearIndependent K (M.col ∘ c) ∧
      Submodule.span K (Set.range (M.col ∘ c)) = Submodule.span K (Set.range M.col) := by
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card hi,he,Matrix.finrank_span_range_col]
  let g := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨⟨a ∘ g,ha.comp g.injective⟩,hi.comp g g.injective,?_⟩
  change Submodule.span K (Set.range ((M.col ∘ a) ∘ g)) = _
  rw [g.surjective.range_comp,he]

theorem full_minor (M : Matrix X Y K) :
    ∃ (u : Fin M.rank → X) (v : Fin M.rank → Y), (M.submatrix u v).det ≠ 0 := by
  obtain ⟨u,hu,_⟩ := columns Mᵀ
  have he : (Mᵀ.submatrix id u).rank = M.rank := by
    have hl : LinearIndependent K (Mᵀ.submatrix id u).col := hu
    rw [← finrank_span_range_col,finrank_span_eq_card hl,Fintype.card_fin,rank_transpose]
  rw [← transpose_submatrix,rank_transpose] at he
  let e := (Fin.castOrderIso (Matrix.rank_transpose M)).symm.toEquiv
  obtain ⟨v,hv,_⟩ := columns (M.submatrix u id)
  let d := (Fin.castOrderIso he).symm.toEquiv
  let A := M.submatrix (u ∘ e) (v ∘ d)
  have he' : LinearIndependent K A.col := by
    let P := (M.submatrix u id).col ∘ v ∘ d
    have h : LinearIndependent K P := hv.comp d d.injective
    exact h.map' (LinearMap.funLeft K K e)
      (LinearMap.ker_eq_bot.mpr (fun x y hxy => funext fun i => by
        obtain ⟨j,rfl⟩ := e.surjective i
        exact congrFun hxy j))
  exact ⟨u ∘ e,v ∘ d,
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp he')).ne_zero⟩

theorem reduce_rank (M : Matrix X Y ℤ) :
    (M.map (Int.castRingHom K)).rank ≤ (M.map (Int.castRingHom ℝ)).rank := by
  obtain ⟨u,v,hh⟩ := full_minor (M.map (Int.castRingHom K))
  rw [← RingHom.map_det_submatrix] at hh
  have hi : (M.submatrix u v).det ≠ 0 := fun he => hh (by rw [he,map_zero])
  have hr : ((M.map (Int.castRingHom ℝ)).submatrix u v).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    exact Int.cast_ne_zero.mpr hi
  have ht := (M.map (Int.castRingHom ℝ)).rank_submatrix_le u v
  rwa [rank_of_det_ne_zero hr,Fintype.card_fin] at ht

end LogRank.FlipTest
