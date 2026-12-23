module

public import StructureCompetition.IsolatedGaps.Dilation

/-! Every exact-degree coefficient vector admits a canonical centered monic representative. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def offset (n : ℕ) (Y : ℝ[X]) := -(Y.coeff (n-1))/((n:ℝ)*Y.coeff n)
def centered (n : ℕ) (Y : ℝ[X]) := C ((Y.coeff n)⁻¹) * taylor (offset n Y) Y
def betaRow (n : ℕ) (Y : ℝ[X]) := (centered n Y).coeff (n-3)
def canonical (n : ℕ) (Y : ℝ[X]) :=
  dilate n (root3 (betaRow n Y)) (centered n Y)

variable {l : Level} {Y : ℝ[X]} {n : ℕ} {z g : ℝ}

lemma nonzero_lead (hd : Y.natDegree = n) (hn : 0 < n) : Y.coeff n ≠ 0 := by
  have h : Y ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  rw [← hd,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h

theorem center_block (hd : Y.natDegree = l.degree) :
    MonicBlock l.height (centered l.degree Y) := by
  have hh := l.degree_pos
  have hn : 0 < l.degree := by omega
  have h₁ : (l.degree:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht := nonzero_lead hd hn
  apply block_of_rows (l := l)
  · rw [centered,natDegree_C_mul (inv_ne_zero ht),natDegree_taylor,hd]
  · rw [centered,coeff_C_mul,translate_top hd.le,inv_mul_cancel₀ ht]
  rw [centered,coeff_C_mul,translate_next hd.le hn,offset]
  have he := mul_ne_zero h₁ ht
  rw [mul_div_cancel₀ _ he,add_neg_cancel,mul_zero]

theorem center_zero (hd : Y.natDegree = l.degree) (hz : betaRow l.degree Y = 0) :
    Head l (centered l.degree Y) ((centered l.degree Y).coeff (l.degree-2)) 0
      ((centered l.degree Y).coeff (l.degree-5)) :=
  ⟨center_block hd,rfl,hz,rfl⟩

theorem canonical_head (hd : Y.natDegree = l.degree) (hz : betaRow l.degree Y ≠ 0) :
    Head l (canonical l.degree Y) ((canonical l.degree Y).coeff (l.degree-2)) 1
      ((canonical l.degree Y).coeff (l.degree-5)) := by
  have hh := l.degree_pos
  refine ⟨dilate_block (l := l) (center_block hd) (root3_ne hz),rfl,?_,rfl⟩
  rw [canonical,dilate_row _ (root3_ne hz) _ (by omega),cube_root3]
  exact div_self hz

lemma fixed_center {β : ℝ} (h : Head l Y z β g) : centered l.degree Y = Y := by
  have he : offset l.degree Y = 0 := by rw [offset,h.center,neg_zero,zero_div]
  simp [centered,he,h.top]

lemma fixed_third {β : ℝ} (h : Head l Y z β g) : betaRow l.degree Y = β := by
  rw [betaRow,fixed_center h,h.2.2.1]

theorem fixed_canonical (h : Head l Y z 1 g) : canonical l.degree Y = Y := by
  have hr : root3 1 = 1 := by simpa using root3_cube 1
  rw [canonical,fixed_third h,fixed_center h,hr,dilate_one]

end

end StructureCompetition.IsolatedGaps
