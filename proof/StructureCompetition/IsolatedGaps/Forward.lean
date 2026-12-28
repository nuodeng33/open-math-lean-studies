module

public import StructureCompetition.IsolatedGaps.Promotion

/-! All normalized one-step readouts belong to the joint image of the destination. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Next (l : Level) (Y : ℝ[X]) :=
  (∃ z g, Head l Y z 0 g) ∨ (∃ z g, Head l Y z 1 g ∧ z < 0)

def Covered (l : Level) (c : ℝ) (Y : ℝ[X]) :=
  (∃ z g, Head l Y z 0 g) ∨
    ∃ z g, Head l Y z 1 g ∧ (Hit l .plus c Y ∨ Hit l .minus c Y)

def Basic (l : Level) (c : ℝ) (S : Reg) :=
  (∃ Y z g, Head l Y z 0 g ∧ S = augment (old (zeroSlice l z g) l) Y) ∨
    ∃ σ b s, Bare l b ∧ S = family l σ c b s

variable {l m : Level} {S W : Reg} {Y Z : ℝ[X]} {z g c : ℝ}

lemma Next.covered (h : Next l Y) (c : ℝ) : Covered l c Y := by
  rcases h with h|⟨z,g,hy,hz⟩
  · exact Or.inl h
  refine Or.inr ⟨z,g,hy,?_⟩
  by_contra! hm
  exact hz.not_ge (le_trans (by norm_num) (miss_bounds hy hm).1.le)

theorem Covered.space (h : Covered l c Y) : ∃ S, Basic l c S ∧ Y ∈ S := by
  rcases h with ⟨z,g,hy⟩|⟨z,g,_,⟨b,hb,s,hm⟩|⟨b,hb,s,hm⟩⟩
  · exact ⟨_,Or.inl ⟨_,z,g,hy,rfl⟩,new_mem _ _⟩
  · exact ⟨_,Or.inr ⟨.plus,b,s,hb,rfl⟩,hm⟩
  exact ⟨_,Or.inr ⟨.minus,b,s,hb,rfl⟩,hm⟩

lemma Basic.cases_head (h : Basic l c W) :
    (∃ Y z g, Head l Y z 0 g ∧ W = augment (old (zeroSlice l z g) l) Y) ∨
    ∃ Y z g a, Head l Y z 1 g ∧ 1 ≤ a ∧ W = augment (old (normal l z g a) l) Y := by
  rcases h with h|⟨σ,b,s,hb,rfl⟩
  · exact Or.inl h
  exact Or.inr ⟨_,_,_,σ.code,head_add l (fold l σ c b s) 1 hb.1,
    by cases σ <;> norm_num [Side.code],rfl⟩

lemma normal_shift (l : Level) (z g a : ℝ) :
    z + ((normal l z g a).h6+(normal l z g a).d) = -z^2-a := by
  simp only [normal,slopeU,slopeD]
  ring

lemma one_base (hm : m.height = l.height+3) (P : Prefix) : Base P (old P l) l.height := by
  apply starting_base
  intro he
  subst l
  cases m <;> contradiction

theorem one_gate (hm : m.height = l.height+3) (hw : Basic l c W)
    (hs : Program W 1 S) (hz : Z ∈ S) (hd : Z.natDegree = m.degree)
    (ht : Z.coeff m.degree = 1) : Next m Z ∧ S = augment W Z := by
  rcases hw.cases_head with ⟨Y,z,g,hy,rfl⟩|⟨Y,z,g,a,hy,ha,rfl⟩
  · obtain ⟨he,hz'⟩ := promote hm (one_base hm _) hy hs hz hd ht
    simp only [zeroSlice,add_zero] at hz'
    exact ⟨Or.inl ⟨_,_,hz'⟩,he⟩
  obtain ⟨he,hz'⟩ := promote hm (one_base hm _) hy hs hz hd ht
  have he₁ : 1+((normal l z g a).h5+(normal l z g a).e) = 1 := by simp [normal]
  rw [he₁,normal_shift] at hz'
  exact ⟨Or.inr ⟨_,_,hz',by nlinarith [sq_nonneg z]⟩,he⟩

theorem one_gate_covered (hm : m.height = l.height+3) (hw : Basic l c W)
    (hs : Program W 1 S) (hz : Z ∈ S) (hd : Z.natDegree = m.degree)
    (ht : Z.coeff m.degree = 1) (d : ℝ) : Covered m d Z :=
  (one_gate hm hw hs hz hd ht).1.covered d

end

end StructureCompetition.IsolatedGaps
