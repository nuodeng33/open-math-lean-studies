module

public import LogRank.KernelNet
public import LogRank.BatchBasis
public import LogRank.FractionalRound

/-!
A polynomial family of implicit linear descriptions can be converted
to a menu of strips of the actual Boolean table. Only the ranks at
the chosen parameter values matter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open Matrix Finset MvPolynomial Ridge Sparse

variable {X Y J Z ι : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype ι] [Fintype Z]
    {f : X → Y → Bool} {r g d k : ℕ}

def kernelPower (r g k : ℕ) := 2*k*(r+1)*(4*(r+1)+1)^(4*g)

theorem kernel_precision (r g k : ℕ) :
    2*(k:ℝ)*((r:ℝ)+1) ≤ (kernelPower r g k:ℝ)*rankRadius r g ^ 2 := by
  unfold kernelPower rankRadius
  push_cast
  have hp : 0 < 4*((r:ℝ)+1)+1 := by positivity
  apply le_of_eq
  rw [div_pow,one_pow,← pow_mul,show 2*g*2 = 4*g by omega,← mul_div_assoc,mul_one]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')).symm

omit [Fintype X] [Fintype Y] in
theorem thin_kernel (hg : 0 < g) (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col))
    (A : Matrix (Fin r) J ℝ) (hA : r ≤ g*A.rank)
    (S : Finset X)
    (hh : ∀ x ∈ S, ∃ w : Fin r → ℝ, Aᵀ *ᵥ w = 0 ∧
      ∀ i, |rowCode f c x i - w i| < rankRadius r g) :
    Thin f (retain (2*g) r) S := by
  let L := LinearMap.ker Aᵀ.mulVecLin
  have hr : A.rank + Module.finrank ℝ L = r := by
    have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [finrank_range_mulVecLin,rank_transpose,Module.finrank_pi,Fintype.card_fin] at h
    exact h
  have hL : Module.finrank ℝ L ≤ retain g r := by
    rw [le_retain hg]
    have he := congrArg (g * ·) hr
    rw [Nat.mul_add] at he
    omega
  change ((bitMatrix f).submatrix (Subtype.val : ↥S → X) id).rank ≤ _
  rw [Energy.basis_rank _ _ hc]
  apply rank_round_fraction (f := fun x j => f x (c j)) (S := S) hg L hL
  intro x hx
  obtain ⟨w,hw,he⟩ := hh x hx
  refine ⟨w,hw,?_⟩
  rw [dist_pi_lt_iff (rankRadius_pos _ _)]
  exact fun i => by rw [Real.dist_eq]; exact he i

def kernelCost (r g k d p : ℕ) :=
  (kernelPower r g k * (r * (2*d)) + 1)^p

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem menu_of_net {D : ℕ} (hg : 0 < g) (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col))
    (A : Z → Matrix (Fin r) J ℝ)
    (hr : ∀ z, r ≤ g*(A z).rank)
    (S : Finset X) (hh : ∀ y ∈ S, ∃ z, (A z)ᵀ *ᵥ rowCode f c y = 0)
    (hn : ∃ U : Finset Z, U.card ≤ D ∧
      ∀ y, (∃ z, (A z)ᵀ *ᵥ rowCode f c y = 0) →
        ∃ z ∈ U, ∃ w : Fin r → ℝ, (A z)ᵀ *ᵥ w = 0 ∧
          ∀ i, |rowCode f c y i - w i| < rankRadius r g) :
    Library (Thin f (retain (2*g) r)) S D := by
  classical
  obtain ⟨U,hU,h⟩ := hn
  let V (z : Z) := S.filter fun y => ∃ w : Fin r → ℝ, (A z)ᵀ *ᵥ w = 0 ∧
    ∀ i, |rowCode f c y i - w i| < rankRadius r g
  refine ⟨U.image V,card_image_le.trans hU,?_,fun y hy => ?_⟩
  · intro T hT
    obtain ⟨z,_,rfl⟩ := mem_image.mp hT
    exact thin_kernel hg c hc _ (hr z) _ fun y hy => (mem_filter.mp hy).2
  obtain ⟨z,hz,hw⟩ := h y (hh y hy)
  exact ⟨V z,mem_image_of_mem _ hz,mem_filter.mpr ⟨hy,hw⟩⟩

omit [Fintype Y] in
theorem kernel_menu (hg : 0 < g) (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col))
    (B : Matrix (Fin r) J (MvPolynomial ι ℝ)) (x : Z → ι → ℝ)
    (hd : ∀ i j, (B i j).totalDegree ≤ d)
    (hk : kernelCost r g k d (Fintype.card ι) < 2^k)
    (hr : ∀ z, r ≤ g*(dictionary B (x z)).rank)
    (S : Finset X) (hh : ∀ y ∈ S, ∃ z, (dictionary B (x z))ᵀ *ᵥ rowCode f c y = 0) :
    Library (Thin f (retain (2*g) r)) S (kernelCost r g k d (Fintype.card ι)) := by
  classical
  obtain ⟨U,hU,h⟩ := kernel_net B x (rowCode f c) hd (by positivity : (0:ℝ) < r+1)
    (rowCode_energy _ _) (rankRadius_pos r g) (kernel_precision r g k)
    (by rw [Fintype.card_fin]; exact hk)
  rw [Fintype.card_fin] at hU
  exact menu_of_net hg c hc (fun z => dictionary B (x z)) hr S hh ⟨U,hU,h⟩

end LogRank
