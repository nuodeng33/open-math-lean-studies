module

public import StructureCompetition.TranslatedMatrices.Columns

/-! Complementary rows and an explicit annihilator identity. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n} {x : Vec n}

def axis (i : Fin n) : Vec n := Pi.single i 1

def row (W : Space n) (i : Fin n) :=
  axis i - ∑ j : Index W, column j i • axis j.val

lemma axis_left (i : Fin n) (x : Vec n) : axis i ⬝ᵥ x = x i := by
  rw [axis,single_dotProduct,one_mul]

lemma axis_right (i : Fin n) (x : Vec n) : x ⬝ᵥ axis i = x i := by
  rw [axis,dotProduct_single,mul_one]

lemma vec_ext {v w : Vec n} (h : ∀ y, v ⬝ᵥ y = w ⬝ᵥ y) : v = w :=
  funext fun i => by simpa only [axis_right] using h (axis i)

lemma row_dot (W : Space n) (i : Fin n) (x : Vec n) :
    row W i ⬝ᵥ x = x i - interpolate W x i := by
  rw [row,sub_dotProduct,axis_left,sum_dotProduct,interpolate,Finset.sum_apply]
  simp only [smul_dotProduct,axis_left,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma row_zero (i : Index W) : row W i.val = 0 := by
  apply vec_ext
  intro y
  rw [row_dot,interpolate_at,sub_self,zero_dotProduct]

lemma row_perp (W : Space n) (i : Fin n) : Perp W (row W i) := by
  intro y hy
  rw [row_dot,interpolate_eq hy,sub_self]

theorem perp_dual :
    x ∈ W ↔ ∀ y, Perp W y → y ⬝ᵥ x = 0 := by
  refine ⟨fun hx _ hy => hy x hx,fun h => ?_⟩
  have he : x = interpolate W x := by
    funext i
    exact sub_eq_zero.mp (by rw [← row_dot]; exact h _ (row_perp W i))
  exact he.symm ▸ interpolate_mem W x

theorem perp_expand (hx : Perp W x) : ∑ i : Fin n, x i • row W i = x := by
  apply vec_ext
  intro y
  rw [sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul,row_dot]
  change x ⬝ᵥ (y - interpolate W y) = _
  rw [dotProduct_sub,hx _ (interpolate_mem _ _),sub_zero]

def correction (W : Space n) (v : Vec n) :=
  ∑ i : Index W, (v ⬝ᵥ column i) • axis i.val

theorem corrected_perp (W : Space n) (v : Vec n) : Perp W (v - correction W v) := by
  apply perp_iff.mpr
  intro i
  rw [sub_dotProduct,correction,sum_dotProduct]
  simp [smul_dotProduct,axis_left,pivot_entry]

end

end StructureCompetition.TranslatedMatrices
