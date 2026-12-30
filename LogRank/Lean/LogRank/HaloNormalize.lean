module

public import LogRank.HaloRead
public import LogRank.HaloRatio
public import LogRank.HaloCosts

/-! Two unit lists, all column operators, and column-space control after normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

open Module
variable [Fintype X]

theorem gram_range [Fintype I] (V : Matrix X I ℝ) :
    LinearMap.range (V * Vᵀ).mulVecLin = LinearMap.range V.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact ⟨Vᵀ *ᵥ v, by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩
  rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_self_mul_transpose]

theorem inherit_col [Fintype I] (W : Matrix X I ℝ) (U : Submodule ℝ (X → ℝ))
    (h : ∀ i, (W * Wᵀ).col i ∈ U) (j : I) : W.col j ∈ U := by
  have he : LinearMap.range W.mulVecLin ≤ U := by
    rw [← gram_range W, range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact he ⟨Pi.single j 1, mulVec_single_one _ _⟩

variable [DecidableEq X]

theorem Joint.normalize (h : Joint f E O) (ha : 0 < a) (hb : 0 < b)
    (hE : ∀ i, E i i = a) (hO : ∀ i, O i i = b)
    (U : Submodule ℝ (X → ℝ)) (hc : ∀ i, O.col i ∈ U) :
    ∃ (z : X → Fin E.rank → ℝ) (u : X → Fin O.rank → ℝ)
      (L : Y → Matrix (Fin O.rank) (Fin E.rank) ℝ),
      Reads f z u L (a/b) ∧
      (∀ i, z i ⬝ᵥ z i = 1) ∧ (∀ j, (fun i => u i j) ∈ U) := by
  obtain ⟨V,W,T,hV,hW,ht,hr⟩ := h.raw
  have hv (i : X) : V i ⬝ᵥ V i = a := by rw [← gram_entry, hV, hE]
  have hw (i : X) : W i ⬝ᵥ W i = b := by rw [← gram_entry, hW, hO]
  have hV' (i : X) : V i ⬝ᵥ V i ≤ a/b*b := by rw [hv, div_mul_cancel₀ _ hb.ne']
  have hread := adjust V W T (fun _ => b) (div_pos ha hb) hV' hw (fun _ => hb) ht hr
  rw [Real.sqrt_div ha.le, div_mul_cancel₀ _ (sqrt_pos.mpr hb).ne'] at hread
  refine ⟨_,_,_,hread,?_,?_⟩
  · intro i
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, sq_sqrt ha.le, hv, inv_mul_cancel₀ ha.ne']
  intro j
  exact U.smul_mem _ (inherit_col W U (by rwa [hW]) j)

theorem Joint.power_read (h : Joint f E O) (ha : b ≤ a) (hb : 0 < b)
    (hE : ∀ i, E i i = a) (hO : ∀ i, O i i = b) (hd : 0 < d) :
    ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
      (L : Y → Matrix (Fin m) (Fin n) ℝ),
      n + m ≤ (E.rank + O.rank)^d ∧ Reads f z u L (price a b d) ∧
      (∀ i, z i ⬝ᵥ z i = 1) ∧ price a b d ≤ 1 + (a-b) / (d * b) := by
  have ho := odd_pos hb ha hd
  obtain ⟨z,u,L,hr,hz,_⟩ := (h.shells_joint d).normalize (ho.trans_le (even_ge_odd ha d)) ho
    (fun i => (diagonals hE hO d i).1) (fun i => (diagonals hE hO d i).2) ⊤ (by simp)
  exact ⟨_,_,z,u,L,capacity E O d,hr,hz,price_upper hb ha hd⟩

end LogRank.Halo
