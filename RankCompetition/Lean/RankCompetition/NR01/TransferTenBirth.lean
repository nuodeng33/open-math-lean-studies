module

public import RankCompetition.NR01.TransferTenRidge
public import RankCompetition.NR01.TransferTenOrder

/-! Prefixes of the removed family have exact birth sets.
The new subsets are precisely those containing the labels
dropped by edges to earlier vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

abbrev NineSets := Collection (Fin 9)

def Birth (A : NineSets) (X D : Finset (Fin 9)) : Prop :=
  D ⊆ X ∧ ∀ S ⊆ X, (∃ Y ∈ A, S ⊆ Y) ↔ ¬ D ⊆ S

inductive Swept : NineSets → Prop
  | empty : Swept ∅
  | add {A : NineSets} {X D : Finset (Fin 9)} :
      Swept A → X.card = 5 → X ∉ A → Birth A X D → Swept (insert X A)

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

def earlier (f : V9 →ₗ[ℝ] ℝ) (s : Finset (Points R.U R.c)) : Prop :=
  ∀ x ∈ s, ∀ y : Points R.U R.c, f x.val < f y.val → y ∈ s

theorem birth {D : Points R.U R.c → Fin 9 → V9} (hD : Directions D)
    {f : V9 →ₗ[ℝ] ℝ} (hf : Good D f) {s : Finset (Points R.U R.c)} (hs : R.earlier f s)
    {x} (hx : x ∈ s) (hm : ∀ y ∈ s, f x.val ≤ f y.val) :
    Birth ((s.erase x).image fun y => active y.val) (active x.val) (incoming D f x) := by
  refine ⟨filter_subset _ _,?_⟩
  intro S hS
  constructor
  · rintro ⟨Y,hY,hy⟩ h
    obtain ⟨y,h',rfl⟩ := mem_image.mp hY
    obtain ⟨hn,hs'⟩ := mem_erase.mp h'
    exact (hD.lt_of_incoming hf hn.symm (h.trans hy)).not_ge (hm _ hs')
  intro h
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  obtain ⟨ha,hf'⟩ := mem_filter.mp hi
  obtain ⟨y,t,ht,he,hy,hk,_⟩ := hD.pivot R.ray x ha
  have hl : f x.val < f y.val := by
    rw [he,map_add,map_smul,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos ht hf')
  have hne : y ≠ x := fun h' => hy (h'.symm ▸ ha)
  exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨hne,hs x hx y hl⟩),
    fun j hj => hk j (hS hj) (fun e => hn (e ▸ hj))⟩

theorem swept_prefix {D : Points R.U R.c → Fin 9 → V9} (hD : Directions D)
    {f : V9 →ₗ[ℝ] ℝ} (hf : Good D f) {s : Finset (Points R.U R.c)} (hs : R.earlier f s) :
    Swept (s.image (fun y => active y.val)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,image_empty]
      exact .empty
    obtain ⟨x,hx,hm⟩ := s.exists_min_image (fun y => f y.val) he
    have ht : R.earlier f (s.erase x) := by
      intro y hy z hz
      have hy' := (mem_erase.mp hy).2
      exact mem_erase.mpr ⟨fun e => (lt_of_le_of_lt (hm _ hy') hz).ne (congrArg (fun v => f v.val) e.symm),hs y hy' z hz⟩
    have hn : active x.val ∉ (s.erase x).image (fun y => active y.val) := by
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact (mem_erase.mp hy).1 (active_injective R.U R.c he)
    have heq : insert (active x.val) ((s.erase x).image (fun y => active y.val)) =
        s.image (fun y => active y.val) := by
      rw [← image_insert (fun y : Points R.U R.c => active y.val) x,insert_erase hx]
    rw [← heq]
    exact .add (ih _ (erase_ssubset hx) ht) (R.cardinal x) hn (R.birth hD hf hs hx hm)

theorem swept : Swept R.below := by
  obtain ⟨D,hD⟩ := R.gen.directions
  obtain ⟨f,hf,hs⟩ := R.order hD
  exact R.swept_prefix hD hf (s := R.minus) fun x hx y he =>
    by_contra fun h => (hs x hx y h).not_ge he.le

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
