module

public import LogRank.DualBandMenu

/-! The extra lower bound persists on an arbitrary larger table with a full cube on selected coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

def project (p : I → Y) : (Y → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v i := v (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Complete (f : X → Y → Bool) (p : I → Y) :=
  ∀ w : I → Bool, ∃ x, ∀ i, f x (p i) = w i

variable [Fintype X] [Fintype Y] [Fintype I] {p : I → Y}

omit [Fintype X] [Fintype I] in
theorem restrict_lower (L : FreeIndex Y d) {w : I → Bool} {r : ℝ} {v : Y → ℝ}
    (he : ∀ i, v (p i) = bit w i) (hh : Fails (L.val.map (project p)) w r) :
    r ≤ strategyErr (freeStrategy Y d) L v := by
  rw [strategyErr_eq_infDist_S,Metric.le_infDist (freeStrategy_nonempty _ _ _)]
  intro u hu
  obtain ⟨i,hi⟩ := hh _ (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)
  apply le_trans _ (dist_le_pi_dist v u (p i))
  rw [Real.dist_eq,he]
  exact hi

omit [Fintype I] in
theorem Complete.lower (h : Complete f p) {r : ℝ}
    (hf : ∀ (A B : Submodule ℝ (I → ℝ)), finrank ℝ A ≤ d → finrank ℝ B ≤ d →
      ∃ w, Fails A w r ∧ Fails B w r) : r ≤ freeMenuError f d 2 := by
  apply le_csInf (W_set_nonempty (freeStrategy Y d) (targets f) (by decide : 0 < 2))
  rintro _ ⟨T,hT,ht,rfl⟩
  obtain ⟨a,b,he⟩ : ∃ a b, ∀ i ∈ T, i = a ∨ i = b := by
    rcases ht.eq_or_lt with hh|hh
    · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hh
      exact ⟨a,b,by simp⟩
    obtain ⟨a,ha⟩ := hT
    exact ⟨a,a,fun i hi => .inl (card_le_one.mp (by omega : T.card ≤ 1) i hi a ha)⟩
  have dim (i : FreeIndex Y d) : finrank ℝ (i.val.map (project p)) ≤ d :=
    (Submodule.finrank_map_le _ _).trans i.property
  obtain ⟨w,hw,hw'⟩ := hf _ _ (dim a) (dim b)
  obtain ⟨x,hx⟩ := h w
  have eq (i : I) : (bitMatrix f).row x (p i) = bit w i := by simp [bit,hx]
  apply le_trans _ (menuPointErr_le_menuErr _ (targets_compact f) T hT (row_target f x))
  apply le_inf'
  intro i hi
  rcases he i hi with rfl|rfl
  · exact restrict_lower _ eq hw
  exact restrict_lower _ eq hw'

theorem Complete.quarter (h : Complete f p) (hd : d+1 < Fintype.card I) :
    1/4 ≤ freeMenuError f d 2 :=
  h.lower fun _ _ h₁ h₂ => spare (by omega) (by omega)

theorem Complete.sixth (h : Complete f p) (hd : d < Fintype.card I) :
    1/6 ≤ freeMenuError f d 2 := by
  apply h.lower
  intro U V ha hb
  obtain ⟨w,hu,hv⟩ := asymmetric (ha.trans_lt hd) (hb.trans_lt hd)
  refine ⟨w,hu,fun v hV => ?_⟩
  obtain ⟨i,hi⟩ := hv v hV
  exact ⟨i,le_trans (by norm_num : (1:ℝ)/6 ≤ 1/4) hi⟩

end LogRank.DualBand
