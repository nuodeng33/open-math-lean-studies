module

public import MAISO2Stencil

@[expose] public section

/-! Extrapolate a uniform mean constraint from a short interval of
policies to the common bridge policy, for actual randomized Plans. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

def interpolate (π τ : Policy Q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Policy Q :=
  fun q => ⟨(1-t)*(π q:ℝ)+t*(τ q:ℝ),add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (π q).property.1)
    (mul_nonneg ht.1 (τ q).property.1),by
    linarith [mul_le_mul_of_nonneg_left (π q).property.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (τ q).property.2 ht.1]⟩

theorem interpolate_one (π τ : Policy Q) :
    interpolate π τ (t:=1) ⟨zero_le_one,le_rfl⟩ = τ := by
  ext q
  simp [interpolate]

def noiseTail (J k n : ℕ) (ζ : ℝ) :=
  Real.sqrt ((momentRate (2*growth J) ζ)^n * (2*(1/4:ℝ)^k))

omit [Fintype G] in
theorem Plan.propagate (hg : Plan Q K ζ n g) (i : G) (x : Table (K i))
    (π τ : Policy Q) {J k : ℕ} (hJ : 0 < J) (hk : 0 < k)
    {m ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, t ≤ 1/J →
        |g (interpolate π τ ht) i x-m| ≤ ε) :
    |g τ i x-m| ≤ noiseTail J k n ζ + growth J ^ k * ε := by
  obtain ⟨v,hv,h1,hE⟩ := signed_sites hJ hk
  let P := fun j => interpolate π τ (site_unit hJ hk j)
  let R := 2*growth J
  let z := fun j => site J k j/R
  have hp : 0 < R := by unfold R; linarith [growth_one J]
  have hA (q : Q) : ∃ a d : ℝ, a^2 ≤ 1/4 ∧ d^2 ≤ R^2 ∧
      ∀ j, freqAt ζ (P j) q = 1/2+(1-2*ζ)*(a+d*z j) := by
    refine ⟨(π q:ℝ)-1/2, R*((τ q:ℝ)-(π q:ℝ)),?_,?_,?_⟩
    · nlinarith [(π q).property.1,(π q).property.2]
    · rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      have d1 : -1 ≤ (τ q:ℝ)-(π q:ℝ) := by linarith [(τ q).property.1,(π q).property.2]
      have d2 : (τ q:ℝ)-(π q:ℝ) ≤ 1 := by linarith [(τ q).property.2,(π q).property.1]
      nlinarith
    · intro j
      simp only [freqAt,P,z,interpolate]
      field_simp
      ring
  have hb := hg.moment_bound i x P z R hA (stencil v)
  have hh : |∑ j, stencil v j*g (P j) i x| ≤ noiseTail J k n ζ :=
    Real.abs_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left (hE n)
      (pow_nonneg (zero_le_one.trans (momentRate_ge R ζ)) _)))
  have hnone : P none = τ := interpolate_one _ _
  rw [Fintype.sum_option,hnone] at hh
  simp only [stencil,one_mul,neg_mul,Finset.sum_neg_distrib] at hh
  have hsmall : |∑ j, v j*(g (P (some j)) i x-m)| ≤ growth J ^ k * ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hv he)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hs _ (site_unit hJ hk (some j)) (site_range hJ hk j).2) (abs_nonneg _))
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,h1,one_mul] at hsmall
  rw [←sub_add_sub_cancel (g τ i x) (∑ j, v j*g (P (some j)) i x) m]
  exact (abs_add_le _ _).trans (add_le_add (by simpa [sub_eq_add_neg] using hh) hsmall)

#print axioms Plan.propagate

end
end MAIS.O2.Radius
