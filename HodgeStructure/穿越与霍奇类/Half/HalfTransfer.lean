import HalfStable

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {H J Y : Type} [MetricSpace H]

def passes (F : Y → H → ℝ) (K : Set H) (j : ℕ) (r : ℝ) : Prop :=
  ∃ T : Finset Y, T.Nonempty ∧ T.card ≤ j ∧ ∀ x ∈ K, ∃ y ∈ T, F y x ≤ r

def level (F : Y → H → ℝ) (K : Set H) (j : ℕ) :=
  sInf {r : ℝ | passes F K j r}

variable {S : J → Set H} {F : Y → H → ℝ} {K : Set H} {j : ℕ}

theorem bound (hK : IsCompact K) (hne : K.Nonempty)
    (hl : ∀ y, ∃ a, ∀ x ∈ K, strategyErr S a x ≤ F y x)
    {r : ℝ} (hr : passes F K j r) : W S K j ≤ r := by
  classical
  obtain ⟨T,ht,hc,h⟩ := hr
  choose f hf using hl
  refine (W_le_menuErr S hK hne (T.image f) (ht.image f)
    (card_image_le.trans hc)).trans ?_
  rw [menuErr_le_iff S hne _ _ _ hK]
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x hx
  exact (Finset.inf'_le (f := fun a => strategyErr S a x)
    (mem_image_of_mem f hy)).trans ((hf y x hx).trans hxy)

theorem approximation [Nonempty J] (hK : IsCompact K) (hj : 1 ≤ j)
    (hu : ∀ a, ∀ ε : ℝ, 0 < ε → ∃ y, ∀ x ∈ K, F y x ≤ strategyErr S a x + ε)
    {r : ℝ} (hr : W S K j < r) : passes F K j r := by
  classical
  obtain ⟨t,⟨T,ht,hc,rfl⟩,htr⟩ := exists_lt_of_csInf_lt (W_set_nonempty S K hj) hr
  choose f hf using fun a => hu a _ (sub_pos.mpr htr)
  refine ⟨T.image f,ht.image f,card_image_le.trans hc,fun x hx => ?_⟩
  obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_inf' ht (fun b => strategyErr S b x)
  have h := menuPointErr_le_menuErr S hK T ht hx
  unfold menuPointErr at h
  rw [e] at h
  exact ⟨_,mem_image_of_mem f ha,(hf a x hx).trans (by linarith)⟩

theorem transfer [Nonempty J] (hK : IsCompact K) (hne : K.Nonempty) (hj : 1 ≤ j)
    (hl : ∀ y, ∃ a, ∀ x ∈ K, strategyErr S a x ≤ F y x)
    (hu : ∀ a, ∀ ε : ℝ, 0 < ε → ∃ y, ∀ x ∈ K, F y x ≤ strategyErr S a x + ε) :
    level F K j = W S K j := by
  have hb : ∀ r, passes F K j r → W S K j ≤ r := fun _ => bound hK hne hl
  have hn : {r | passes F K j r}.Nonempty :=
    ⟨_,approximation hK hj hu (lt_add_one (W S K j))⟩
  apply le_antisymm _ (le_csInf hn hb)
  by_contra! h
  obtain ⟨r,hlr,hrr⟩ := exists_between h
  exact hrr.not_ge (csInf_le ⟨_,hb⟩ (show r ∈ {t | passes F K j t} from
    approximation hK hj hu hlr))

end HalfTest
