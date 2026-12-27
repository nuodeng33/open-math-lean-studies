module

public import StructureCompetition.IsolatedGaps.Meet

/-! Squared coefficient norms, exact homogeneity and injectivity away from the early space. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

lemma Rule.scale {V : Reg} {D : Finset ℕ} {f : ℝ[X] → ℝ[X]} (r : Rule V D f)
    (a : ℝ) (p : ℝ[X]) : f (a • p) = a • f p := by
  refine (r.eq_iff ?_).mpr ?_
  · intro i hi
    rw [smul_eq_C_mul,coeff_C_mul,r.cleared p i hi,mul_zero]
  rw [← smul_sub]
  exact V.smul_mem _ (r.difference _)

lemma Rule.at_zero {V : Reg} {D : Finset ℕ} {f : ℝ[X] → ℝ[X]} (r : Rule V D f) :
    f 0 = 0 := r.fix (by intro i _;simp)

lemma normSq_scale (l : Level) (t : ℝ) (p : ℝ[X]) : normSq l (t • p) = t^2 * normSq l p := by
  simp only [normSq,smul_eq_C_mul,coeff_C_mul,mul_pow,Finset.mul_sum]

lemma normSq_row (l : Level) (p : ℝ[X]) {i : ℕ} (hi : i < l.degree-3) :
    p.coeff i ^ 2 ≤ normSq l p :=
  Finset.single_le_sum (f := fun j => p.coeff j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr hi)

lemma normSq_eq {l : Level} {p : ℝ[X]} (hp : p.natDegree ≤ l.degree-4) :
    normSq l p = 0 ↔ p = 0 := by
  constructor
  · intro he
    have := l.degree_pos
    ext i
    rw [coeff_zero]
    by_cases hi : i < l.degree-3
    · have hh := (normSq_row l p hi).trans_eq he
      nlinarith
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rintro rfl
  exact normSq_zero _

lemma normSq_radius (l : Level) (c : ℝ) (σ : Side) (p : ℝ[X]) :
    normSq l p ≤ 2 * radius l σ c p + 8 * displacement l c ^ 2 := by
  let q := unitRow l (2*σ.sign*displacement l c)
  have he : normSq l q = 4*displacement l c ^ 2 := by
    dsimp only [q]
    rw [normSq_unit]
    cases σ <;> simp only [Side.sign] <;> ring
  have h : normSq l p ≤ 2 * normSq l (p-q) + 2 * normSq l q := by
    simp only [normSq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [coeff_sub]
    nlinarith [sq_nonneg (p.coeff i - 2*q.coeff i)]
  rw [he] at h
  change normSq l p ≤ 2 * normSq l (p-q) + 8 * displacement l c ^ 2
  linarith

def pairSq (l : Level) (z g : ℝ) (p : ℝ[X]) :=
  normSq l (strip (normal l z g 1) l p) + normSq l (strip (normal l z g 2) l p)

lemma pairSq_scale (l : Level) (z g t : ℝ) (p : ℝ[X]) :
    pairSq l z g (t • p) = t^2 * pairSq l z g p := by
  rw [pairSq,pairSq,(strip_rule _ _).scale,(strip_rule _ _).scale,
    normSq_scale,normSq_scale,mul_add]

theorem pairSq_pos {l : Level} {p : ℝ[X]} (z g : ℝ)
    (hd : p.natDegree ≤ l.degree-4) (hp : Off baseRows p) (hn : p ≠ 0) :
    0 < pairSq l z g p := by
  by_contra! hz
  unfold pairSq at hz
  have he : p-0 ∈ early := by
    rw [← pair_injective l z g]
    intro σ
    rw [(strip_rule _ _).at_zero,← normSq_eq (strip_bare _ _ hd).1]
    have h₁ := normSq_nonneg l (strip (normal l z g 1) l p)
    have h₂ := normSq_nonneg l (strip (normal l z g 2) l p)
    cases σ <;> simp only [Side.code] <;> linarith
  rw [sub_zero] at he
  exact hn (base_rule.zero he hp)

end

end StructureCompetition.IsolatedGaps
