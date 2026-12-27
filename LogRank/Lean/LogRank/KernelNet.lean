module

public import LogRank.KernelScore

/-! A finite menu of actual kernels suffices to approximate all
targets admitted by a polynomial family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open Matrix Finset MvPolynomial

variable {Z T ι I J : Type} [Fintype Z] [Fintype T] [Fintype ι] [Fintype I] [Fintype J]
    {d m k : ℕ} {R ε : ℝ}

theorem Scores.threshold (M : Matrix Z T ℝ) (hk : M.rank < 2^k) :
    ∃ U : Finset Z, U.card ≤ M.rank ∧
      ∀ y, (∃ z, M z y = 1) → ∃ z ∈ U, 1/(2:ℝ)^k < |M z y| := by
  classical
  obtain ⟨b,hb⟩ := spanner M
  refine ⟨univ.image b,card_image_le.trans (by simp),fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := hy
  by_contra! hn
  have hs := hb z y
  rw [hz,abs_one] at hs
  have hh := hs.trans (sum_le_sum (s := univ)
    (fun i _ => hn (b i) (mem_image_of_mem b (mem_univ _))))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),one_mul] at hh
  exact hk.not_ge (by exact_mod_cast hh)

open Ridge in
/-- Only a rank bound for the score matrix is needed to select
representative systems. The bound must survive common rescaling. -/
theorem net_of_rank {D : ℕ} (A : Z → Matrix I J ℝ) (u : T → I → ℝ)
    (hR : 0 < R) (hu : ∀ y, u y ⬝ᵥ u y ≤ R) (he : 0 < ε)
    (hm : 2*(k:ℝ)*R ≤ (m:ℝ)*ε^2) (hk : D < 2^k)
    [DecidableEq I]
    (hr : ∀ t : ℝ, (Matrix.of fun z y => kerScore (t • A z) (u y) R m).rank ≤ D) :
    ∃ U : Finset Z, U.card ≤ D ∧
      ∀ y, (∃ z, (A z)ᵀ *ᵥ u y = 0) →
        ∃ z ∈ U, ∃ w : I → ℝ, (A z)ᵀ *ᵥ w = 0 ∧ ∀ i, |u y i - w i| < ε := by
  classical
  obtain ⟨t,_,ht⟩ := kerScore_scale A u hR hu he hm
  let M := Matrix.of fun z y => kerScore (t • A z) (u y) R m
  have hb : M.rank ≤ D := hr t
  obtain ⟨U,hU,h⟩ := Scores.threshold M (hb.trans_lt hk)
  refine ⟨U,hU.trans hb,fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := hy
  have hh : M z y = 1 := by
    apply kerScore_hit
    rw [transpose_smul,smul_mulVec]
    rw [hz,smul_zero]
  obtain ⟨z',hz',he'⟩ := h y ⟨z,hh⟩
  change _ < |kerScore (t • A z') (u y) R m| at he'
  rw [abs_of_nonneg (kerScore_nonneg (t • A z') (u y) hR (hu y) m)] at he'
  exact ⟨z',hz',ht z' y he'⟩

open Ridge in
/-- The chosen indices need not have a prescribed parameter distribution,
and the bound does not charge for the number of tests or equations. -/
theorem kernel_net (B : Matrix I J (MvPolynomial ι ℝ)) (x : Z → ι → ℝ)
    (u : T → I → ℝ) (hd : ∀ i j, (B i j).totalDegree ≤ d)
    (hR : 0 < R) (hu : ∀ y, u y ⬝ᵥ u y ≤ R) (he : 0 < ε)
    (hm : 2*(k:ℝ)*R ≤ (m:ℝ)*ε^2)
    (hk : (m*(Fintype.card I*(2*d))+1)^Fintype.card ι < 2^k) :
    ∃ U : Finset Z, U.card ≤ (m*(Fintype.card I*(2*d))+1)^Fintype.card ι ∧
      ∀ y, (∃ z, (dictionary B (x z))ᵀ *ᵥ u y = 0) →
        ∃ z ∈ U, ∃ w : I → ℝ, (dictionary B (x z))ᵀ *ᵥ w = 0 ∧
          ∀ i, |u y i - w i| < ε := by
  classical
  let A (z : Z) := dictionary B (x z)
  apply net_of_rank A u hR hu he hm hk
  intro t
  have hh := kerScore_rank _ x u R m (scaled_degree B t hd)
  simp only [scaled_dictionary] at hh
  exact hh

end LogRank
