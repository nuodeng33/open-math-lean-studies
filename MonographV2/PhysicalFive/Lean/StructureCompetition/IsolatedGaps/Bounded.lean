module

public import StructureCompetition.IsolatedGaps.UnitBox

/-! Uniformly bounded misses after removal of the free early readouts. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

theorem uniform_bound (l : Level) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc (2:ℝ) 4, ∀ g ∈ Icc (-1:ℝ) 1, ∀ p : ℝ[X],
      p.natDegree ≤ l.degree-4 → Off baseRows p → δ*normSq l p ≤ pairSq l z g p := by
  obtain ⟨δ,hδ,h⟩ := unit_bound l
  refine ⟨δ,hδ,?_⟩
  intro z hz g hg p hd hp
  by_cases hn : p = 0
  · rw [hn,normSq_zero,mul_zero]
    exact add_nonneg (normSq_nonneg ..) (normSq_nonneg ..)
  have he := (normSq_nonneg l p).lt_of_ne (Ne.symm (mt (normSq_eq hd).mp hn))
  let a := (Real.sqrt (normSq l p))⁻¹
  have hne : a ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr he)
  have h₁ : (a • p).natDegree ≤ l.degree-4 := by rw [natDegree_smul _ hne]; exact hd
  have h₂ : Off baseRows (a • p) := by
    intro i hi
    rw [smul_eq_C_mul,coeff_C_mul,hp i hi,mul_zero]
  have ha : a^2 = (normSq l p)⁻¹ := by rw [show a = (Real.sqrt (normSq l p))⁻¹ by rfl,
    inv_pow,Real.sq_sqrt he.le]
  have h₃ : normSq l (a • p) = 1 := by rw [normSq_scale,ha,inv_mul_cancel₀ he.ne']
  have hu := h z hz g hg _ h₁ h₂ h₃
  rwa [pairSq_scale,ha,mul_comm,← div_eq_mul_inv,le_div_iff₀ he] at hu

def active (l : Level) (Y : ℝ[X]) (z : ℝ) := clearEarly (tail l Y z 1)

variable {l : Level} {Y : ℝ[X]} {z g c : ℝ}

lemma active_degree (hy : Head l Y z 1 g) : (active l Y z).natDegree ≤ l.degree-4 := by
  have h := program_degree program_early _ (clearEarly_mem (tail l Y z 1))
  have hh := l.degree_pos
  have ht := hy.tail_degree
  have e := natDegree_sub_le (tail l Y z 1) (tail l Y z 1-clearEarly (tail l Y z 1))
  rw [sub_sub_cancel] at e
  exact e.trans (by omega)

lemma active_eq (P : Prefix) (l : Level) (Y : ℝ[X]) (z : ℝ) :
    strip P l (active l Y z) = reduced P l Y z 1 := by
  symm
  rw [reduced,(strip_rule _ _).invariant]
  exact old_V _ _ (early_le_V _ (clearEarly_mem _))

theorem pair_miss (hy : Head l Y z 1 g) (hm : Miss l c Y) :
    pairSq l z g (active l Y z) < 8 := by
  have hh := (miss_bounds hy hm).2.2
  obtain ⟨hp,hn⟩ := (miss_iff hy c).mp hm
  have h₁ := normSq_radius l c .plus (residual l .plus Y z g)
  have h₂ := normSq_radius l c .minus (residual l .minus Y z g)
  rw [pairSq,active_eq,active_eq]
  change normSq l (residual l .plus Y z g) + normSq l (residual l .minus Y z g) < 8
  linarith [sq_nonneg g]

theorem bounded_miss (l : Level) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ[X]) (z g c : ℝ), Head l Y z 1 g → Miss l c Y →
      normSq l (active l Y z) < C := by
  obtain ⟨δ,hδ,h⟩ := uniform_bound l
  refine ⟨8/δ,by positivity,?_⟩
  intro Y z g c hy hm
  obtain ⟨h₁,h₂,h₃⟩ := miss_bounds hy hm
  have hg : g ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (displacement l c)]
  have hd := h z ⟨h₁.le,h₂.le⟩ g hg _ (active_degree hy) (base_rule.cleared _)
  rw [lt_div_iff₀ hδ,mul_comm]
  exact hd.trans_lt (pair_miss hy hm)

end

end StructureCompetition.IsolatedGaps
