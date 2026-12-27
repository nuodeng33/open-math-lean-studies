module

public import RankCompetition.NR01.OddGraph
public import RankCompetition.NR01.TransferTenCounts

/-! Remove a label and normalize by the sum of the remaining
coordinates. A generic ten-coordinate slice has no affine
point supported on just the removed label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

abbrev V10 := Fin 10 → ℝ
abbrev V9 := Fin 9 → ℝ

structure Input (W : Submodule ℝ V10) (b : V10) : Prop where
  gen : Generic W b
  pos : ∀ i, 0 < b i
  ray : NoRay W
  dim : finrank ℝ W = 5

def crop (a : Fin 10) : V10 →ₗ[ℝ] V9 :=
  LinearMap.pi fun i => LinearMap.proj (a.succAbove i)

def total : V9 →ₗ[ℝ] ℝ := weight (fun _ => 1)

def ratio (a : Fin 10) (b : V10) : V10 →ₗ[ℝ] ℝ :=
  (total (crop a b))⁻¹ • total.comp (crop a)

def tilt (a : Fin 10) (b : V10) : V10 →ₗ[ℝ] V9 :=
  crop a - (ratio a b).smulRight (crop a b)

def reduced (W : Submodule ℝ V10) (b : V10) (a : Fin 10) :=
  W.map (tilt a b)

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

lemma crop_at (a : Fin 10) (z : V10) (i : Fin 9) : crop a z i = z (a.succAbove i) := rfl

lemma total_eq (x : V9) : total x = ∑ i, x i := by simp [total,weight_apply]

lemma total_pos {x : V9} (hp : ∀ i, 0 ≤ x i) (hne : x ≠ 0) : 0 < total x := by
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := he
  rw [total_eq]
  exact sum_pos' (fun j _ => hp j) ⟨i,mem_univ _,(hp i).lt_of_ne hi.symm⟩

lemma not_removed (a : Fin 10) (S : Finset (Fin 9)) : a ∉ S.image a.succAbove := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact a.succAbove_ne i he

lemma remaining {i : Fin 10} (h : i ≠ a) : ∃ j : Fin 9, a.succAbove j = i := by
  exact Fin.exists_succAbove_eq_iff.mpr h

lemma cover {P : Fin 10 → Prop} (h₀ : P a) (h₁ : ∀ i : Fin 9, P (a.succAbove i)) : ∀ i, P i := by
  intro i
  by_cases he : i = a
  · exact he.symm ▸ h₀
  obtain ⟨j,rfl⟩ := remaining he
  exact h₁ j

lemma image_active {z : V10} (ha : a ∉ active z) :
    (active (crop a z)).image a.succAbove = active z := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rwa [mem_active,crop_at,← mem_active] at hj
  intro hi
  obtain ⟨j,rfl⟩ := remaining (show i ≠ a from fun e => ha (e ▸ hi))
  exact ⟨j,by rw [mem_active,crop_at,← mem_active];exact hi,rfl⟩

lemma active_scaled {I : Type*} [Fintype I] (x : I → ℝ) {t : ℝ} (ht : t ≠ 0) :
    active (t • x) = active x := by
  ext i
  simp [ht]

lemma vertex_of_card {I : Type*} [Fintype I] {U : Submodule ℝ (I → ℝ)} {c x : I → ℝ}
    (hg : Generic U c) (hx : Feasible U c x) (hc : (active x).card = finrank ℝ U) :
    Vertex U c x := by
  have h := hg.surj hx.1 (Subset.refl _)
  exact ⟨hx,determines_of_inj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi,Fintype.card_coe,hc])).mpr h)⟩

namespace Input
variable (H : Input W b)

include H in
lemma crop_ne (a : Fin 10) {y : V10} (hy : y-b ∈ W) : crop a y ≠ 0 := by
  intro e
  have hs : univ.image a.succAbove ⊆ active y := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_active.mpr (congrFun e j)
  have h := (card_le_card hs).trans (H.gen.card_le hy)
  rw [card_image_of_injective _ Fin.succAbove_right_injective,card_univ,Fintype.card_fin,H.dim] at h
  omega

include H in
lemma crop_kernel (a : Fin 10) {w : V10} (hw : w ∈ W) (he : crop a w = 0) : w = 0 := by
  have h (i : Fin 9) : w (a.succAbove i) = 0 := congrFun he i
  rcases le_total 0 (w a) with h₀|h₀
  · exact H.ray w hw (cover h₀ fun i => (h i).ge)
  apply neg_eq_zero.mp
  apply H.ray _ (W.neg_mem hw)
  exact cover (a := a) (neg_nonneg.mpr h₀) fun i => neg_nonneg.mpr (h i).le

include H in
lemma base_pos (a : Fin 10) : 0 < total (crop a b) :=
  total_pos (fun i => (H.pos (a.succAbove i)).le) (H.crop_ne a (by simp))

end Input

end RankCompetition.NR01.Odd.Ten.CapGeometry
