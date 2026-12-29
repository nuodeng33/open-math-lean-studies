module

public import LogRank.AbundantThreshold

/-! Remove the rare words. No support of the requested size survives in the shatterer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable {D U : Finset X} {V : Finset Y}

theorem restrict_tag (f : X → Y → Bool) (y : Y) (h : D ⊆ U) :
    tag f D y = D ∩ tag f U y := by
  ext x
  simp only [tag,mem_filter,mem_inter]
  exact ⟨fun hx => ⟨hx.1,h hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩

theorem trace_bound (f : X → Y → Bool) (V : Finset Y) (U : Finset X) (d : ℕ)
    (h : ∀ D ⊆ U, D.card = d → ¬ (V.image (tag f U)).Shatters D) :
    (V.image (tag f U)).card ≤ (small U d).card := by
  apply (card_le_card_shatterer _).trans
  apply card_le_card
  intro S hS
  have hs := mem_shatterer.mp hS
  obtain ⟨A,ha,hsa⟩ := hs.exists_superset
  obtain ⟨y,_,rfl⟩ := mem_image.mp ha
  have hsu : S ⊆ U := hsa.trans (filter_subset _ _)
  refine mem_filter.mpr ⟨mem_powerset.mpr hsu,?_⟩
  by_contra! hn
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq hn.le
  exact h D (hd.trans hsu) he (Shatters.mono_right hd hs)

theorem prune {P : Finset X → Finset X}
    (h : ∀ D ∈ small U d, D.card = d → P D ⊆ D) (f : X → Y → Bool) (V : Finset Y) :
    ((V \ marked f V U d P).image (tag f U)).card ≤ (small U d).card := by
  apply trace_bound
  intro D hd hc hs
  have hm : D ∈ small U d := mem_filter.mpr ⟨mem_powerset.mpr hd,hc.le⟩
  obtain ⟨A,ha,hw⟩ := hs (h D hm hc)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  have he := mem_sdiff.mp hy
  apply he.2
  exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hm,hc⟩,mem_filter.mpr
    ⟨he.1,(restrict_tag f y hd).trans hw⟩⟩

end LogRank.Abundant
