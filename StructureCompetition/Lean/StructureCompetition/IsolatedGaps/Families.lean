module

public import StructureCompetition.IsolatedGaps.Fold

/-! Full output subspaces and the exact membership test by descending elimination. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def family (l : Level) (σ : Side) (c : ℝ) (b : ℝ[X]) (s : ℝ) : Reg :=
  let z := fold l σ c b s
  let g := b.coeff (l.degree-5)
  augment (old (normal l z g σ.code) l) (header l z 1 + b)

def Hit (l : Level) (σ : Side) (c : ℝ) (Y : ℝ[X]) :=
  ∃ b, Bare l b ∧ ∃ s, Y ∈ family l σ c b s

def residual (l : Level) (σ : Side) (Y : ℝ[X]) (z g : ℝ) :=
  reduced (normal l z g σ.code) l Y z 1

variable {l : Level} {Y b d : ℝ[X]} {z g : ℝ} {σ : Side} {c s t : ℝ}

theorem family_rank (hb : Bare l b) (σ : Side) (c s : ℝ) :
    finrank ℝ (family l σ c b s) = l.budget+2 :=
  state_rank _ (head_add l (fold l σ c b s) 1 hb.1).degree

lemma family_iff (hy : Head l Y z 1 g) (hb : Bare l b) :
    Y ∈ family l σ c b s ↔ residual l σ Y z g = b ∧ fold l σ c b s = z := by
  simp only [family]
  constructor
  · intro hm
    obtain ⟨hz,_,hg⟩ := hy.read (head_add _ _ _ hb.1) hm
    rw [← hz,← hg] at hm
    exact ⟨(readout_iff hy hb).mp hm,hz.symm⟩
  rintro ⟨he,hz⟩
  have hg : b.coeff (l.degree-5) = g := by
    rw [← he]
    exact hy.reduced_fifth _
  rw [hz,hg,readout_iff hy hb]
  exact he

theorem unique_choices (hy : Head l Y z 1 g) (hb : Bare l b) (hd : Bare l d)
    (hs : Y ∈ family l σ c b s) :
    Y ∈ family l σ c d t ↔ b = d ∧ (t = s ∨ t = -s) := by
  obtain ⟨he,hz⟩ := (family_iff hy hb).mp hs
  rw [family_iff hy hd,he,← fold_choices l σ c b s t]
  by_cases h : b = d
  · subst d
    rw [hz]
  simp [h]

theorem hit_iff (hy : Head l Y z 1 g) (σ : Side) (c : ℝ) :
    Hit l σ c Y ↔ threshold σ z ≤ radius l σ c (residual l σ Y z g) := by
  rw [← fold_exists]
  constructor
  · rintro ⟨b,hb,s,hm⟩
    obtain ⟨he,hz⟩ := (family_iff hy hb).mp hm
    exact ⟨s,by rw [he,hz]⟩
  rintro ⟨s,he⟩
  have hb : Bare l (residual l σ Y z g) := hy.bare _
  exact ⟨_,hb,s,(family_iff hy hb).mpr ⟨rfl,he⟩⟩

theorem boundary_readout (hy : Head l Y z 1 g)
    (he : threshold σ z = radius l σ c (residual l σ Y z g)) :
    Y ∈ family l σ c (residual l σ Y z g) 0 := by
  have hb : Bare l (residual l σ Y z g) := hy.bare _
  rw [family_iff hy hb,fold_iff,he]
  simp

def Miss (l : Level) (c : ℝ) (Y : ℝ[X]) :=
  ¬Hit l .plus c Y ∧ ¬Hit l .minus c Y

theorem miss_iff (hy : Head l Y z 1 g) (c : ℝ) :
    Miss l c Y ↔ radius l .plus c (residual l .plus Y z g) < 4-z ∧
      radius l .minus c (residual l .minus Y z g) < z-2 := by
  rw [Miss,hit_iff hy,hit_iff hy,not_le,not_le,threshold,threshold,Side.sign,Side.sign,
    show 1 - 1 * (z-3) = 4-z by ring,show 1 - -1 * (z-3) = z-2 by ring]

end

end StructureCompetition.IsolatedGaps
