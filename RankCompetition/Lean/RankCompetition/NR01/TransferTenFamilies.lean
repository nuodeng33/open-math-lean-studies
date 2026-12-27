module

public import RankCompetition.NR01.TransferTenDelete

/-! Active sets of the reduced slice divide into two disjoint
families according to their position relative to the cut. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

abbrev Collection (I : Type*) := Finset (Finset I)

variable {I : Type*} [Fintype I] {U : Submodule ℝ (I → ℝ)} {c : I → ℝ}

def masks (U : Submodule ℝ (I → ℝ)) (c : I → ℝ) : Collection I :=
  univ.image (fun y : Points U c => active y.val)

@[simp] lemma mem_masks {S : Finset I} : S ∈ masks U c ↔ ∃ y : Points U c, active y.val = S := by
  simp [masks]

@[simp] lemma masks_card (U : Submodule ℝ (I → ℝ)) (c : I → ℝ) :
    (masks U c).card = Fintype.card (Points U c) := by
  rw [masks,card_image_of_injective _ (active_injective U c),card_univ]

def Complete (A : Collection I) := ∀ X ∈ A, X.card = 5

lemma complete (hg : Generic U c) (hd : finrank ℝ U = 5) : Complete (masks U c) := by
  intro X hX
  obtain ⟨x,rfl⟩ := mem_masks.mp hX
  exact (hg.basis x.property).card.trans hd

omit [Fintype I] in
lemma Complete.equal {A : Collection I} (h : Complete A)
    {X Y : Finset I} (hx : X ∈ A) (hy : Y ∈ A) (hs : X ⊆ Y) : X = Y :=
  eq_of_subset_of_card_le hs ((h _ hy).trans (h _ hx).symm).le

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

def below : Collection (Fin 9) := R.minus.image fun y => active y.val

def above : Collection (Fin 9) := R.minusᶜ.image fun y => active y.val

@[simp] lemma mem_below (y : Points R.U R.c) : active y.val ∈ R.below ↔ y ∈ R.minus := by
  rw [below,mem_image]
  exact ⟨fun ⟨x,hx,he⟩ => (active_injective R.U R.c he) ▸ hx,fun h => ⟨y,h,rfl⟩⟩

@[simp] lemma mem_above (y : Points R.U R.c) : active y.val ∈ R.above ↔ y ∉ R.minus := by
  rw [above,mem_image]
  exact ⟨fun ⟨x,hx,he⟩ => (active_injective R.U R.c he) ▸ (mem_compl.mp hx),
    fun h => ⟨y,mem_compl.mpr h,rfl⟩⟩

lemma partition : R.below ∪ R.above = masks R.U R.c := by
  rw [above,below,← image_union,union_compl]
  ext S
  rw [mem_image,mem_masks]
  simp

lemma separate : Disjoint R.below R.above := by
  apply disjoint_left.mpr
  intro X hX hY
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
  exact (R.mem_above _).mp hY hy

lemma below_sub : R.below ⊆ masks R.U R.c :=
  by rw [← R.partition]; exact subset_union_left

lemma above_sub : R.above ⊆ masks R.U R.c :=
  by rw [← R.partition]; exact subset_union_right

lemma complete_below : Complete R.below :=
  fun _ h => complete R.gen R.dim _ (R.below_sub h)

lemma complete_above : Complete R.above :=
  fun _ h => complete R.gen R.dim _ (R.above_sub h)

lemma correspondence (S : Finset (Fin 9)) :
    S.image a.succAbove ∈ masks W b ↔ S ∈ R.above := by
  rw [mem_masks,R.correspond,above,mem_image]
  simp only [mem_compl,R.not_minus]
  exact exists_congr fun _ => and_comm

lemma get_above (x : Points W b) (ha : a ∉ active x.val) :
    ∃ S ∈ R.above, active x.val = S.image a.succAbove := by
  obtain ⟨y,hy,h⟩ := R.retained x ha
  exact ⟨_,(R.mem_above _).mpr hy,h⟩

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
