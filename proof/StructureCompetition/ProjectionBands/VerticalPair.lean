module

public import StructureCompetition.Triangulation.StretchSpec

/-! Interpolation on adjacent closed segments, allowing an endpoint label twice. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Triangulation
open scoped Classical
noncomputable section

namespace Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

def Adj (i j : Fin (n+1)) :=
  i ≤ j ∧ ∀ k, k ≤ i ∨ j ≤ k

def mix (a b t : ℝ) := a + (b-a)*t

lemma between {a b t : ℝ} (h : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    mix a b t ∈ Icc a b := by
  have hn := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn ht.1),
    by unfold mix; linarith only [mul_le_mul_of_nonneg_left ht.2 hn]⟩

lemma fill {a b y : ℝ} (h : y ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, mix a b t = y := by
  rcases (h.1.trans h.2).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix,le_antisymm h.1 (h.2.trans_eq e.symm)]⟩
  have hp := sub_pos.mpr e
  refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right h.2 a)⟩,?_⟩
  rw [mix,mul_div_cancel₀ _ hp.ne',add_sub_cancel]

def Match (a b : Fin (n+1) → ℝ) (x y : ℝ) :=
  ∃ i j, Adj i j ∧ ∃ t ∈ Icc (0:ℝ) 1, mix (a i) (a j) t = x ∧ mix (b i) (b j) t = y

variable {a b : Fin (n+1) → ℝ} {x y : ℝ}

lemma Match.flip (h : Match a b x y) : Match b a y x := by
  obtain ⟨i,j,hij,t,ht,e,f⟩ := h
  exact ⟨i,j,hij,t,ht,f,e⟩

lemma Match.bounds (h : Match a b x y) (ha : Monotone a) :
    a 0 ≤ x ∧ x ≤ a (Fin.last n) := by
  obtain ⟨i,j,hij,t,ht,rfl,_⟩ := h
  have H := between (ha hij.1) ht
  exact ⟨(ha (Fin.zero_le _)).trans H.1,H.2.trans (ha (Fin.le_last _))⟩

lemma at_wall (a b : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Match a b (a i) (b i) :=
  ⟨i,i,⟨le_rfl,fun _ => le_total _ _⟩,0,⟨le_rfl,zero_le_one⟩,by simp [mix],by simp [mix]⟩

lemma match_exists (b : Fin (n+1) → ℝ) (lo : a 0 ≤ x) (hi : x ≤ a (Fin.last n)) :
    ∃ y, Match a b x y := by
  let S := Finset.univ.filter fun i => a i ≤ x
  have mem (i) : i ∈ S ↔ a i ≤ x := by simp [S]
  obtain ⟨i,h,top⟩ := Finset.exists_max_image S id ⟨0,(mem _).mpr lo⟩
  by_cases last : i = Fin.last n
  · have e := le_antisymm ((mem i).mp h) (last.symm ▸ hi)
    exact ⟨b i,e ▸ at_wall a b i⟩
  have lt := (Fin.le_last i).lt_of_ne last
  let j : Fin (n+1) := ⟨i.val+1,by omega⟩
  have ij : i < j := Nat.lt_succ_self _
  have h₁ : x ≤ a j := le_of_not_gt fun hh => ij.not_ge (top j ((mem j).mpr hh.le))
  obtain ⟨t,ht,eq⟩ := fill (show x ∈ Icc (a i) (a j) from ⟨(mem _).mp h,h₁⟩)
  have ad : Adj i j := ⟨ij.le,fun k =>
    (le_or_gt k i).imp_right fun h => show i.val+1 ≤ k.val from h⟩
  exact ⟨_,i,j,ad,t,ht,eq,rfl⟩

end Vertical

end
end StructureCompetition.ProjectionBands
