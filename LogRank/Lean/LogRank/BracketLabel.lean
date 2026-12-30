module

public import LogRank.BracketSection

/-! Two sets record possible positive and negative contributions.
Their difference is valid everywhere and exact on the sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y]

abbrev Label (Y : Type) := Finset Y × Finset Y

def region (v : Y → ℝ) := univ.filter fun y => 0 < v y
def stamp (v : Y → ℝ) : Label Y := (region v,region (-v))
def join (a b : Label Y) : Label Y := (a.1 ∪ b.1,a.2 ∪ b.2)
def lower (a : Label Y) := a.1 \ a.2

def Bounds (S : Finset Y) (v : Y → ℝ) (a : Label Y) :=
  (∀ i, i ∉ a.2 → 0 ≤ v i) ∧ lower a ⊆ region v ∧
  ∀ i ∈ S, (i ∈ a.1 ↔ 0 < v i) ∧ (i ∈ a.2 ↔ v i < 0)

@[simp] theorem in_region {i : Y} : i ∈ region v ↔ 0 < v i := by simp [region]

theorem exact_stamp (S : Finset Y) (v : Y → ℝ) : Bounds S v (stamp v) := by
  refine ⟨fun i hi => ?_,sdiff_subset,fun i _ => ?_⟩
  · simpa [stamp] using hi
  simp [stamp]

theorem scale_stamp {c : ℝ} (h : 0 < c) (v : Y → ℝ) : stamp (c • v) = stamp v := by
  apply Prod.ext
  · ext i
    simp [stamp,Pi.smul_apply,h]
  ext i
  simp [stamp,Pi.smul_apply]
  exact ⟨fun hl => lt_of_not_ge fun hr => (not_lt.mpr (mul_nonneg h.le hr)) hl,
    fun hl => mul_neg_of_pos_of_neg h hl⟩

variable {a' b' : Label Y}

theorem Bounds.agree (ha : Bounds S v a') (i : Y) (hi : i ∈ S) :
    i ∈ lower a' ↔ 0 < v i := by
  rw [lower,mem_sdiff,(ha.2.2 i hi).1,(ha.2.2 i hi).2]
  exact ⟨And.left,fun h => ⟨h,not_lt.mpr h.le⟩⟩

theorem assemble (ha : Bounds S v a') (hb : Bounds S w b')
    (hv : agrees S P v) (hw : agrees S P w) : Bounds S (v+w) (join a' b') := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hi)
    exact add_nonneg (ha.1 i h₁) (hb.1 i h₂)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr h')
    rw [in_region,Pi.add_apply]
    rcases mem_union.mp h with he | he
    · exact add_pos_of_pos_of_nonneg (in_region.mp (ha.2.1
        (mem_sdiff.mpr ⟨he,h₁⟩))) (hb.1 i h₂)
    exact add_pos_of_nonneg_of_pos (ha.1 i h₁)
      (in_region.mp (hb.2.1 (mem_sdiff.mpr ⟨he,h₂⟩)))
  intro i hi
  simp only [join,mem_union,(ha.2.2 i hi).1,(ha.2.2 i hi).2,(hb.2.2 i hi).1,
    (hb.2.2 i hi).2,Pi.add_apply]
  by_cases hp : i ∈ P
  · have h₁ := (hv i hi).1 hp
    have h₂ := (hw i hi).1 hp
    grind
  have h₁ := (hv i hi).2 hp
  have h₂ := (hw i hi).2 hp
  grind

end LogRank.Bracket
