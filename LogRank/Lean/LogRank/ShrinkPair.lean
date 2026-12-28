module

public import LogRank.PairRecovery

/-! One doubling step. Two quadratic least-squares problems replace
subspace truncations on the empirical moment and on the detector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


open scoped Kronecker
variable {v : X → I → ℝ} {e ε : ℝ} {U : Matrix (I × I) (I × I) ℝ}
    {T : Matrix Z (I × I) ℝ}

theorem sample_pair_energy (T : Matrix Z (I × I) ℝ) (v : X → I → ℝ) :
    mass (T * (samples v ⊗ₖ samples v)) = ∑ i, ∑ j, en (T *ᵥ pair (v i) (v j)) := by
  rw [mass_after,Fintype.sum_prod_type]
  rfl

theorem sketch_cost (hP : Shrink (samples v) t P) (hU : Shrink Tᵀ s U)
    (hT : (∑ i, ∑ j, en (T *ᵥ pair (v i) (v j))) ≤ (Fintype.card X:ℝ)^2 * s * r) :
    t^2 * mass (U * (P ⊗ₖ P)) ≤ (Fintype.card X:ℝ)^2 * r := by
  have ht := hP.pair_charge T
  rw [sample_pair_energy] at ht
  have hu := hU.left_mass (P ⊗ₖ P)ᵀ
  rw [← mass_trans (_ * U),transpose_mul,hU.symmetric,transpose_transpose,
    ← mass_trans (_ * Tᵀ),transpose_mul,transpose_transpose,transpose_transpose] at hu
  apply le_of_mul_le_mul_left _ hU.pos
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t),ht,hT]

theorem square_dist (hv : ∀ i, en (v i) = 1)
    (hP : Shrink (samples v) t P) (hU : Shrink Tᵀ s U)
    (hT : ∀ i, ∃ w, en (pair (v i) (v i) - Tᵀ *ᵥ w) + s * en w ≤ ε)
    (i : X) :
    en (pair (v i) (v i) - (U * (P ⊗ₖ P)) *ᵥ pair (v i) (v i)) ≤
      2*ε + 8*en (v i - P *ᵥ v i) := by
  let z := pair (v i) (v i)
  obtain ⟨w,hw⟩ := hT i
  have hh : en (z-U *ᵥ z) ≤ ε := (hU.approx z w).trans hw
  rw [← mulVec_mulVec]
  apply le_trans (en_tri _ (U *ᵥ z) _)
  rw [← Matrix.mulVec_sub]
  have ht : en (U *ᵥ (z - (P ⊗ₖ P) *ᵥ z)) ≤ 4*en (v i - P *ᵥ v i) :=
    (hU.short _).trans (pair_loss hP.short _ (hv _))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hh ht) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

theorem Sketch.double [Nonempty X] (h : Sketch v d e) (hv : ∀ i, en (v i) = 1)
    (hc : Recovery v r ε) (hd : 0 < d) (ha : 0 < a) :
    Sketch (fun i => pair (v i) (v i)) ((d/a)^2 * r) (2*ε + 8*(e+a)) := by
  obtain ⟨Z,_,T,s,hs,hT,hr⟩ := hc
  let n := (Fintype.card X:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let t := n*a/d
  obtain ⟨P,hP⟩ := shrink_exists (samples v) (by unfold t; positivity : 0 < t)
  obtain ⟨U,hU⟩ := shrink_exists Tᵀ hs
  refine ⟨U * (P ⊗ₖ P),?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by have := hP.pos; positivity : 0 < t^2)
    apply (sketch_cost hP hU hr).trans_eq
    change n^2 * r = _
    unfold t
    field_simp
  apply le_trans (sum_le_sum fun i _ => square_dist hv hP hU hT i)
  rw [sum_add_distrib,← Finset.mul_sum (a := (8:ℝ)),sum_const,card_univ,nsmul_eq_mul]
  have h₁ := h.restrict hP
  rw [show t*d = n*a from div_mul_cancel₀ _ hd.ne'] at h₁
  unfold n at h₁
  linarith only [h₁]

end LogRank.Compression
