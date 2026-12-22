module

public import StructureCompetition.TranslatedMatrices.Pascal

/-! Rows pulled back through the translation and their growth under finite operations. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def Lift (d : ℕ) (x : ℝ → Vec n) :=
  ∃ (v : ℝ → Vec n) (l : Vec n), Tendsto v atTop (𝓝 l) ∧
    ∀ᶠ t in atTop, x t = (t^d) • ((move n t)ᵀ *ᵥ v t)

namespace Lift

variable {x y : ℝ → Vec n} {d r : ℕ}

lemma zero (n d : ℕ) : Lift d (fun _ => (0 : Vec n)) :=
  ⟨fun _ => 0,0,tendsto_const_nhds,Eventually.of_forall fun _ => by simp⟩

lemma add (hx : Lift d x) (hy : Lift d y) : Lift d (fun t => x t + y t) := by
  obtain ⟨u,a,hu,he⟩ := hx
  obtain ⟨v,b,hv,hf⟩ := hy
  refine ⟨_,_,hu.add hv,?_⟩
  filter_upwards [he,hf] with t h h'
  rw [h,h',mulVec_add,smul_add]

lemma mul {f : ℝ → ℝ} {a : ℝ} (hx : Lift d x) (hf : Tendsto f atTop (𝓝 a)) :
    Lift d (fun t => f t • x t) := by
  obtain ⟨u,b,hu,he⟩ := hx
  refine ⟨_,_,hf.smul hu,?_⟩
  filter_upwards [he] with t ht
  rw [ht,mulVec_smul,smul_comm]

lemma sub (hx : Lift d x) (hy : Lift d y) : Lift d (fun t => x t - y t) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using
    hx.add (hy.mul (tendsto_const_nhds (x := (-1:ℝ))))

lemma sum {ι : Type*} (s : Finset ι) {z : ι → ℝ → Vec n} (h : ∀ i ∈ s, Lift d (z i)) :
    Lift d (fun t => ∑ i ∈ s, z i t) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

lemma reduce (hx : Lift (d+r) x) :
    Lift d (fun t => (t^r)⁻¹ • x t) := by
  obtain ⟨v,b,hv,he⟩ := hx
  refine ⟨v,b,hv,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [ht,pow_add,mul_comm (t^d),mul_smul,inv_smul_smul₀ (pow_ne_zero _ hp.ne')]

lemma raise (hx : Lift d x) (hr : d ≤ r) : Lift r x := by
  obtain ⟨v,b,hv,he⟩ := hx
  have hf := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (r-d)
  refine ⟨_,_,hf.smul hv,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [ht,mulVec_smul,smul_smul,inv_pow]
  congr 1
  rw [← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add,Nat.add_sub_of_le hr]

end Lift

end

end StructureCompetition.TranslatedMatrices
