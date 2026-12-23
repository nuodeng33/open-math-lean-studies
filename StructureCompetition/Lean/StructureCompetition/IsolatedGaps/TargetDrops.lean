module

public import StructureCompetition.IsolatedGaps.PromotedState

/-! The two distinguished target rows depend triangularly on the two distinguished source rows. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def newZ (σ : Side) (z : ℝ) := -z^2-σ.code

def newG (l : Level) (σ : Side) (z g : ℝ) :=
  g-z + (g-z+slopeD l z σ.code)/l.k + newZ σ z

lemma newG_slope (l : Level) (σ : Side) (z g u t : ℝ) :
    newG l σ z (g+t*u) = newG l σ z g + t*((1+1/(l.k:ℝ))*u) := by
  unfold newG
  ring

lemma newG_nonzero (l : Level) : 0 < 1 + 1/(l.k:ℝ) := by positivity

variable {l m : Level}

theorem promoted_log (hm : m.height = l.height+3) (σ : Side) (u : ParamSpace l) :
    MonicBlock m.height (promoted l σ u) ∧
      logDrops m.degree (promoted l σ u) =
        logDrops l.degree (encode l 1 u.1) + logDrops 12 (chosenP l σ u.1).T := by
  let P := chosenP l σ u.1
  have he : m.degree = l.degree+12 := by rw [Level.degree,hm,Level.degree];omega
  have hh := m.degree_pos
  have hg := cap_gap l
  have hw := (extraRead_degree l P u.2).trans (show cap l ≤ m.degree-8 by omega)
  have hf := factor_block P u.2
  have hy := encode_head l 1 u.1
  have hd : MonicBlock m.height (encode l 1 u.1 * factor P u.2) := by
    rw [hm]
    exact multiply l.height_pos (by decide) hy.1 hf
  have hx : 2 ≤ m.height := by omega
  refine ⟨add_short hd (by change (extraRead l P u.2).natDegree < m.degree-1;omega),?_⟩
  rw [promoted,Level.degree,log_short hx hw,← show m.degree = 4*m.height by rfl,he]
  change logDrops (4*l.height+4*3) (encode l 1 u.1*factor P u.2) = _
  rw [logDrops_mul l.height_pos (by decide) hy.1 hf,show 4*3=12 by decide,factor_log]
  rfl

theorem promoted_head (hm : m.height = l.height+3) (σ : Side) (u : ParamSpace l) :
    Head m (promoted l σ u) (newZ σ u.1.1) 1 (newG l σ u.1.1 (fifth l u.1)) := by
  obtain ⟨h₀,he⟩ := promoted_log hm σ u
  refine ⟨h₀,(read_log ..).mp ?_⟩
  rw [he,(encode_head l 1 u.1).log,top_log,chosenP]
  ext
  · exact normal_shift l _ _ _
  · simp [normal]
  simp only [Prod.snd_add,normal,newG,newZ,mul_one]
  have hn := k_nonzero l
  field_simp
  ring

lemma target_encode (hm : m.height = l.height+3) (σ : Side) (u : ParamSpace l) :
    encode m 1 (targetMap l m σ u) = promoted l σ u :=
  (promoted_head hm σ u).encode_decode

end

end StructureCompetition.IsolatedGaps
