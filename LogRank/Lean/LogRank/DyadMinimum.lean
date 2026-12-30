module

public import LogRank.DyadEvent
public import LogRank.DyadTerminal

/-! The minimum is finite, ranging over positive events and subgroups
of the original group. A conditional split and a quotient of a quotient
both remain in this same comparison class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G] [AddCommGroup I] {F : I → A → G}
    {p : Law A} {K L : ℝ} {S : Finset A} {U : AddSubgroup G}

def objective (p : Law A) (F : I → A → G) (K L : ℝ)
    (S : Finset A) (U : AddSubgroup G) :=
  -log (weight p S) + K*size U + L*average (within p S) (trim F U)

theorem attained (p : Law A) (F : I → A → G) (K L : ℝ) :
    ∃ (S : Finset A) (U : AddSubgroup G), 0 < weight p S ∧
      ∀ (T : Finset A) (V : AddSubgroup G), 0 < weight p T →
        objective p F K L S U ≤ objective p F K L T V := by
  let D := univ.filter (fun z : Finset A × AddSubgroup G => 0 < weight p z.1)
  have hD : D.Nonempty :=
    ⟨(univ,⊥),mem_filter.mpr ⟨mem_univ _,by simp [weight_univ]⟩⟩
  obtain ⟨⟨S,U⟩,hs,h⟩ := exists_min_image D
    (fun z => objective p F K L z.1 z.2) hD
  exact ⟨S,U,(mem_filter.mp hs).2,fun T V ht => h (T,V) (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem twice_trim (p : Law A) (F : I → A → G) (U : AddSubgroup G)
    (V : AddSubgroup (G ⧸ U)) :
    average p (trim F (V.comap (project U))) = average p (trim (trim F U) V) := by
  apply E_eq
  intro i _
  exact info_same p fun x y => project_twice U V (F i x) (F i y)

theorem stationary_of_min (hK : 0 ≤ K) (hp : 0 < weight p S)
    (h : ∀ (T : Finset A) (W : AddSubgroup G), 0 < weight p T →
      objective p F K L S U ≤ objective p F K L T W) :
    Stationary (within p S) (trim F U) K L := by
  intro B _ Y b hb V
  have ht : 0 < weight p (S.filter fun a => Y a = b) := by
    rw [weight_split hp]
    exact mul_pos hp hb
  have h' := h _ (V.comap (project U)) ht
  rw [objective,objective,weight_split hp,log_mul hp.ne' hb.ne',within_split hp Y hb,
    twice_trim] at h'
  linarith only [h',mul_le_mul_of_nonneg_left (size_comap U V) hK]

theorem terminal (ht : Binary G) (hf : LinearFamily F) (hK : 0 ≤ K)
    (hl : K+3088 ≤ L) (hu : L ≤ 2*K) (hp : 0 < weight p S) :
    ∃ (T : Finset A) (U : AddSubgroup G), 0 < weight p T ∧
      average (within p T) (trim F U) = 0 ∧
      -log (weight p T) + K*size U ≤ -log (weight p S) + L*average (within p S) F := by
  obtain ⟨T,V,hT,h⟩ := attained p F K L
  have hs : Stationary (within p T) (trim F V) K L := stationary_of_min hK hT h
  have he := hs.vanish (binary_quotient ht V) (hf.trimmed V) hK hl hu
  refine ⟨T,V,hT,he,?_⟩
  have hx := h S ⊥ hp
  rwa [objective,objective,he,mul_zero,add_zero,average_bot,
    show size (⊥ : AddSubgroup G) = 0 by simp [size],mul_zero,add_zero] at hx

end LogRank.Dyad
