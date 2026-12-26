module

public import RankCompetition.TR05.MultiApart

/-!
Coordinates of the binary Segre. Each integer is used as a bit mask,
and the corner columns indexed by distinct masks are independent.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

abbrev Row (d : ℕ) := Finset (Fin d)
abbrev Ambient (d : ℕ) := Row d → ℝ
abbrev Position (d : ℕ) := Fin d → ℝ
abbrev Coeff (d : ℕ) := Piece (Fin d)

def cube (d : ℕ) : Chart (Fin d) (Row d) where
  mask := id
  inj := Function.injective_id
  pivot := ∅
  empty := rfl
  site i := {i}
  single _ := rfl

def binary (d m : ℕ) : Row d := univ.filter fun i => m.testBit i.val
def point (s : Row d) (i : Fin d) : ℝ := if i ∈ s then 1 else 0
def corner (s : Row d) := (cube d).val (point s)
def vertex (d m : ℕ) := corner (binary d m)
def fixed (d : ℕ) (l : List ℕ) : Submodule ℝ (Ambient d) :=
  Submodule.span ℝ (vertex d '' {m | m ∈ l})

@[simp] theorem in_binary (m : ℕ) (i : Fin d) : i ∈ binary d m ↔ m.testBit i.val := by
  simp [binary]

theorem corner_eval (s t : Row d) :
    corner s t = if t ⊆ s then 1 else 0 := by
  change (∏ i ∈ t, point s i) = _
  by_cases h : t ⊆ s
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi => ite_eq_left (h hi)
  obtain ⟨i,hi,hs⟩ := not_subset.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero hi (ite_eq_right hs)

theorem corner_independent : LinearIndependent ℝ (corner (d:=d)) := by
  rw [linearIndependent_iff']
  intro s w he i hi
  by_contra hn
  let z := s.filter fun j => w j ≠ 0
  obtain ⟨m,hm,hmax⟩ := exists_max_image z Finset.card ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  have h := congrFun he m
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [sum_eq_single_of_mem m h₁] at h
  · exact h₂ (by simpa [corner_eval] using h)
  intro j hj ne
  by_cases hw : w j = 0
  · simp [hw]
  have ht : ¬m ⊆ j := fun hs => ne (eq_of_subset_of_card_le hs
    (hmax j (mem_filter.mpr ⟨hj,hw⟩))).symm
  simp [corner_eval,ht]

theorem dim_cube (d : ℕ) : finrank ℝ (Ambient d) = 2^d := by
  simp [Ambient,Row,Fintype.card_finset]

theorem mem_fixed {m : ℕ} {l : List ℕ} (hm : m ∈ l) : vertex d m ∈ fixed d l :=
  Submodule.subset_span ⟨m,hm,rfl⟩

end RankCompetition.TR05.Binary
