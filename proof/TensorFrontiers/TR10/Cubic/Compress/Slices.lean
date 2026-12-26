module

public import TensorFrontiers.TR10.Cubic.Compress.Maps

/-! The ordinary border rank bounds the flattening dimension by openness of independence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

variable {n m r : ℕ}

/-- Conciseness in one leg. For symmetric cubics permutations give the other two. -/
def Concise (U : Tensor 3 n) : Prop :=
  LinearIndependent ℂ (fun i : Fin n => fun j k : Fin n => U ![i,j,k])

namespace Compress

def flat (T : Tensor 3 n) : Cube (Fin n) := fun i j k => T ![i,j,k]

def dimension (T : Tensor 3 n) : ℕ :=
  finrank ℂ (Submodule.span ℂ (Set.range (flat T)))

theorem dimension_cp (A : Factors 3 n r) : dimension (cp A) ≤ r := by
  let g : Fin r → Fin n → Fin n → ℂ := fun t j k => A t 1 j * A t 2 k
  have he (i : Fin n) : flat (cp A) i = ∑ t, A t 0 i • g t := by
    funext j k
    simp [flat,cp,g,Fin.prod_univ_three,Finset.sum_apply,mul_assoc]
  have hs : Submodule.span ℂ (Set.range (flat (cp A))) ≤
      Submodule.span ℂ (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [he]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
  apply (Submodule.finrank_mono hs).trans
  simpa only [Set.finrank,Fintype.card_fin] using (finrank_range_le_card (R := ℂ) g)

theorem dimension_le {T : Tensor 3 n} (hb : Border T r) : dimension T ≤ r := by
  obtain ⟨A,hA⟩ := (border_iff _ _).mp hb
  obtain ⟨κ,a,_,he,hi⟩ := exists_linearIndependent' ℂ (flat T)
  have hfκ : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hc : Continuous (fun U : Tensor 3 n => flat U ∘ a) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  obtain ⟨t,ht⟩ := (((hc.tendsto T).comp hA).eventually hi.eventually).exists
  apply le_trans _ (dimension_cp (A t))
  unfold dimension
  rw [← he,finrank_span_eq_card hi,← finrank_span_eq_card ht]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a (flat (cp (A t)))))

theorem border_mono {T : Tensor 3 n} (hb : Border T r) (h : r ≤ m) : Border T m := by
  induction h with
  | refl => exact hb
  | @step k _ ih =>
    apply closure_mono _ ih
    rintro _ ⟨A,rfl⟩
    refine ⟨Fin.cons 0 A, ?_⟩
    funext w
    simp [cp, Fin.sum_univ_succ]

theorem exact_border {T : Tensor 3 n} (hb : Border T m) (h : m ≤ dimension T)
    (r : ℕ) : Border T r ↔ m ≤ r :=
  ⟨fun hr => h.trans (dimension_le hr), border_mono hb⟩

theorem independent_bound {T : Tensor 3 n} {row : Fin m → Fin n}
    (hi : LinearIndependent ℂ (flat T ∘ row)) : m ≤ dimension T := by
  have he := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range
    row (flat T)) (R := ℂ))
  rwa [finrank_span_eq_card hi, Fintype.card_fin] at he

def Interpolates (T : Tensor 3 n) (row : Fin m → Fin n) (L : Fin n → Fin m → ℂ) : Prop :=
  ∀ i j k, flat T i j k = ∑ s, L i s * flat T (row s) j k

theorem interpolate {T : Tensor 3 n} {row : Fin m → Fin n}
    (hi : LinearIndependent ℂ (flat T ∘ row)) (hle : dimension T ≤ m) :
    ∃ L, Interpolates T row L := by
  have he : Submodule.span ℂ (Set.range (flat T ∘ row)) =
      Submodule.span ℂ (Set.range (flat T)) := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.range_comp_subset_range row (flat T))) ?_
    rw [finrank_span_eq_card hi,Fintype.card_fin]
    exact hle
  have h (i : Fin n) : flat T i ∈ Submodule.span ℂ (Set.range (flat T ∘ row)) :=
    he.symm ▸ Submodule.subset_span ⟨i,rfl⟩
  choose L hL using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i)
  refine ⟨L,fun i j k => ?_⟩
  simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun (congrFun (hL i).symm j) k

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {T : Cube ι}

theorem independent_minor (e : Fin n ≃ ι) (row : κ → ι) (col : κ → ι × ι)
    (h : (Normalize.sample row col T).det ≠ 0) :
    LinearIndependent ℂ (flat (encode e T) ∘ (e.symm ∘ row)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hm : a ᵥ* Normalize.sample row col T = 0 := by
    funext j
    have he := congrFun (congrFun ha (e.symm (col j).1)) (e.symm (col j).2)
    simpa [Finset.sum_apply,flat,encode,vecMul,dotProduct,Normalize.sample] using he
  have hu : IsUnit (Normalize.sample row col T) := by
    rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hi := Matrix.vecMul_injective_of_isUnit hu
  exact fun i => congrFun (hi (hm.trans (zero_vecMul _).symm)) i

end Compress

end TensorFrontiers.TR10.Cubic
