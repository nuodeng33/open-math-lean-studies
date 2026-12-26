module

public import RankCompetition.NR01.TransferLiftObjective

/-! A finite set of nonzero images that works simultaneously
for all linear tests, preserving prescribed zero coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers

open Odd.Slice

variable {I : Type*} [Fintype I] {n : ℕ}

def weightSum (n : ℕ) : Module.Dual ℝ (Fin n → ℝ) where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

def Good (L : Submodule ℝ (Fin n → ℝ)) (V : Finset (Fin n → ℝ)) :=
  ∀ v ∈ V, v ∈ L ∧ v ≠ 0 ∧ ∀ j, 0 ≤ v j

def Chart (A : Map n I) (L : Submodule ℝ (Fin n → ℝ)) (V : Finset (Fin n → ℝ)) :=
  ∀ x, (∀ i, 0 ≤ x i) → A x ≠ 0 → A x ∈ L →
    ∀ ψ : Module.Dual ℝ (Fin n → ℝ), 0 ≤ ψ (A x) →
    ∃ v ∈ V, 0 ≤ ψ v ∧ ∀ j, A x j = 0 → v j = 0

variable {A : Map n I} {L : Submodule ℝ (Fin n → ℝ)}

lemma weight_eq_zero {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) (hz : weightSum n v = 0) :
    v = 0 := funext fun i =>
  (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hv j)).mp hz i (mem_univ i)

omit [Fintype I] in
lemma normalize_weight (ha : Positive A) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hn : A x ≠ 0) (hl : A x ∈ L) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, 0 ≤ (a • x) i) ∧ A (a • x) ∈ L ∧ weightSum n (A (a • x)) = 1 := by
  have hp : 0 < weightSum n (A x) :=
    (show 0 ≤ weightSum n (A x) from sum_nonneg (s := univ) (fun j _ => ha x hx j)).lt_of_ne
      (fun h => hn (weight_eq_zero (ha x hx) h.symm))
  exact ⟨_,inv_pos.mpr hp,fun i => mul_nonneg (inv_pos.mpr hp).le (hx i),
    by rw [map_smul];exact L.smul_mem _ hl,
    by rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']⟩

def SpaceBound (I : Type*) [Fintype I] (m : ℕ) :=
  ∀ (K : Submodule ℝ (I → ℝ)) (b : I → ℝ), Fintype.card (Points K b) ≤ m

theorem chart_exists (ha : Positive A) (L : Submodule ℝ (Fin n → ℝ))
    {m : ℕ} (hm : SpaceBound I m) :
    ∃ V, Good L V ∧ Chart A L V ∧ V.card ≤ m := by
  by_cases he : ∃ x, (∀ i, 0 ≤ x i) ∧ A x ≠ 0 ∧ A x ∈ L
  case neg =>
    exact ⟨∅,fun _ hu => (notMem_empty _ hu).elim,fun x hx hn hl => (he ⟨x,hx,hn,hl⟩).elim,
      by simp⟩
  obtain ⟨x,hx,hn,hl⟩ := he
  obtain ⟨a,_,_,ha',he'⟩ := normalize_weight ha hx hn hl
  let b := a • x
  let K := (L ⊓ (weightSum n).ker).comap A
  let S := Points K b
  let V := univ.image (fun z : S => A z.val)
  have hf (y : I → ℝ) : y - b ∈ K ↔ A y ∈ L ∧ weightSum n (A y) = 1 := by
    change A (y - a • x) ∈ L ⊓ (weightSum n).ker ↔ _
    rw [map_sub, Submodule.mem_inf, L.sub_mem_iff_left ha',
      LinearMap.mem_ker,map_sub,he',sub_eq_zero]
  refine ⟨V,?_,?_,?_⟩
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    obtain ⟨hz,hs⟩ := (hf _).mp z.property.1.1
    exact ⟨hz,fun h => one_ne_zero (hs.symm.trans (by rw [h,map_zero])),ha _ z.property.1.2⟩
  · intro y hy hny hly ψ hψ
    obtain ⟨t,ht,hp,hu,hw⟩ := normalize_weight ha hy hny hly
    have hz : Feasible K b (t • y) := ⟨(hf _).mpr ⟨hu,hw⟩,hp⟩
    have hzero : ∀ z ∈ K, (∀ i, 0 ≤ z i) → ψ.comp A z = 0 := by
      intro z hz hp
      have he : A z ∈ L ⊓ (weightSum n).ker := hz
      have hz' := weight_eq_zero (ha z hp) (LinearMap.mem_ker.mp he.2)
      rw [LinearMap.comp_apply,hz',map_zero]
    obtain ⟨v,hv,hf⟩ := maximize hz hzero
    refine ⟨A v.val,mem_image.mpr ⟨v,mem_univ _,rfl⟩,?_,?_⟩
    · rw [LinearMap.comp_apply,map_smul,map_smul,smul_eq_mul] at hf
      exact (mul_nonneg ht.le hψ).trans hf
    intro j hj
    apply zero_transfer ha hp hv
    rw [map_smul,Pi.smul_apply,smul_eq_mul,hj,mul_zero]
  have hh : V.card ≤ Fintype.card S := card_image_le.trans card_univ.le
  exact hh.trans (hm _ _)

end RankCompetition.NR01.Transfer.Fibers
