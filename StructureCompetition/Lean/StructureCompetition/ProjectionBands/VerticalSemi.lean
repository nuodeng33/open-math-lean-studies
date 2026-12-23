module

public import StructureCompetition.ProjectionBands.VerticalCompact

/-! The graph uses a quantified interpolation coefficient, without division by a gap. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Triangulation
open scoped Classical
noncomputable section

namespace Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

variable {A : Type} [AddCommGroup A] [Module ℝ A]

lemma semi_mix (hu : Walls K u) (i j : Fin (n+1)) {x : A → E} {t y : A → ℝ}
    (hx : PMap x) (ht : IsPoly t) (hy : IsPoly y) :
    Semi (fun p => x p ∈ K ∧ mix (u i (x p)) (u j (x p)) (t p) = y p) := by
  have h₁ : PMap (fun p : A × (ℝ × ℝ) => (x p.1,p.2.1)) :=
    (hx.comp PMap.fst).prod (PMap.fst.comp PMap.snd)
  have h₂ : PMap (fun p : A × (ℝ × ℝ) => (x p.1,p.2.2)) :=
    (hx.comp PMap.fst).prod (PMap.snd.comp PMap.snd)
  have u₁ : IsPoly (fun z : A × (ℝ × ℝ) => z.2.1) := (PMap.fst.comp PMap.snd).scalar
  have u₂ : IsPoly (fun z : A × (ℝ × ℝ) => z.2.2) := (PMap.snd.comp PMap.snd).scalar
  have mixEq : Semi (fun z : A × (ℝ × ℝ) => mix z.2.1 z.2.2 (t z.1) = y z.1) :=
    (u₁.add ((u₂.sub u₁).mul (ht.comp PMap.fst))).eq (hy.comp PMap.fst)
  refine (((hu.graph i).preimage h₁).and
    (((hu.graph j).preimage h₂).and mixEq)).exists_vector.congr ?_
  intro p
  constructor
  · rintro ⟨⟨a,b⟩,⟨hp,he⟩,⟨_,hf⟩,hg⟩
    change u i (x p) = a at he
    change u j (x p) = b at hf
    refine ⟨hp,?_⟩
    rw [he,hf]
    exact hg
  rintro ⟨hp,he⟩
  exact ⟨(u i (x p),u j (x p)),⟨hp,rfl⟩,⟨hp,rfl⟩,he⟩

lemma segment_graph (hu : Walls K u) (hv : Walls K v) (i j : Fin (n+1)) :
    Semi (fun z : (E × ℝ) × ℝ => z.1.1 ∈ K ∧ Adj i j ∧ ∃ t ∈ Icc (0:ℝ) 1,
      mix (u i z.1.1) (u j z.1.1) t = z.1.2 ∧ mix (v i z.1.1) (v j z.1.1) t = z.2) := by
  let B := ((E × ℝ) × ℝ) × ℝ
  have hx : PMap (fun p : B => p.1.1.1) := PMap.fst.comp (PMap.fst.comp PMap.fst)
  have ht : IsPoly (fun p : B => p.2) := PMap.snd.scalar
  have hy : IsPoly (fun p : B => p.1.1.2) := (PMap.snd.comp (PMap.fst.comp PMap.fst)).scalar
  have hr : IsPoly (fun p : B => p.1.2) := (PMap.snd.comp PMap.fst).scalar
  have hs : Semi (fun p : B => p.2 ∈ Icc (0:ℝ) 1) :=
    ((IsPoly.const 0).le ht).and (ht.le (.const 1))
  refine ((Semi.const (Adj i j)).and
    (hs.and ((semi_mix hu i j hx ht hy).and (semi_mix hv i j hx ht hr))).exists_real).congr ?_
  intro z
  constructor
  · rintro ⟨h,t,ht',⟨hk,a⟩,_,b⟩
    exact ⟨hk,h,t,ht',a,b⟩
  rintro ⟨hk,h,t,ht',a,b⟩
  exact ⟨h,t,ht',⟨hk,a⟩,hk,b⟩

lemma relation_semi (hd : Semi (fun x => x ∈ K)) (hu : Walls K u) (hv : Walls K v) :
    Semi (fun z => z ∈ relation K u v) := by
  have hx : PMap (fun z : (E × ℝ) × ℝ => z.1.1) := PMap.fst.comp PMap.fst
  refine ((hd.preimage hx).and
    (Semi.some_finite fun i => Semi.some_finite fun j => segment_graph hu hv i j)).congr ?_
  intro z
  constructor
  · rintro ⟨hk,i,j,_,h⟩
    exact ⟨hk,i,j,h⟩
  rintro ⟨hk,i,j,h⟩
  exact ⟨hk,i,j,hk,h⟩

end Vertical

end
end StructureCompetition.ProjectionBands
