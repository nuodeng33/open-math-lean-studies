module

public import LogRank.HilbertGrowth

/-! The rank of the test matrix can be charged to an actual function
space dimension. There is no limit on the number of parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Matrix Ridge MvPolynomial Relations Sparse

variable {X Y Z T I J : Type} [Fintype X] [Fintype Z] [Fintype I] [Fintype J]
    {f : X → Y → Bool} {r g k : ℕ} {U : Space Z}

theorem kerScore_power_rank [DecidableEq I] (A : Z → Matrix I J ℝ) (u : T → I → ℝ)
    (R : ℝ) (m : ℕ) (h₁ : 1 ≤ U) (ha : ∀ i j, (fun z => A z i j) ∈ U) :
    (Matrix.of fun z y => kerScore (A z) (u y) R m).rank ≤
      dim (U^(m*(Fintype.card I*2))) := by
  let x (z : Z) (a : I × J) := A z a.1 a.2
  let B := Matrix.of fun (i : I) (j : J) => (MvPolynomial.X (i,j) : MvPolynomial (I × J) ℝ)
  have he (z) : dictionary B (x z) = A z := by
    ext i j
    simp [dictionary,B,x]
  obtain ⟨c,L,hL,hh⟩ := kerScore_expression B x u R m
    (d := 1) (fun i j => by simp [B])
  simp only [he] at hh
  simp only [Nat.mul_one] at hL
  let N := U^(m*(Fintype.card I*2))
  let M := Matrix.of fun z y => kerScore (A z) (u y) R m
  have hm : Submodule.span ℝ (Set.range M.col) ≤ N.map (LinearMap.mulLeft ℝ c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hv : (fun z => eval (x z) (L y)) ∈ view x (m*(Fintype.card I*2)) :=
      ⟨L y,hL y,fun _ => rfl⟩
    exact ⟨_,polynomial_in_power h₁ x (fun a => ha a.1 a.2) _ hv,funext fun z => (hh z y).symm⟩
  rw [← finrank_span_range_col]
  exact (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le _ _)

/-- Arbitrary equations in a common function space of controlled
power dimension give an exact rank menu on every covered subset. -/
theorem power_kernel_menu (hg : 0 < g) (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) = columns f)
    (A : Z → Matrix (Fin r) J ℝ)
    (h₁ : 1 ≤ U) (ha : ∀ i j, (fun z => A z i j) ∈ U)
    (hk : dim (U^(kernelPower r g k * (r*2))) < 2^k)
    (hr : ∀ z, r ≤ g*(A z).rank)
    (S : Finset X) (hh : ∀ y ∈ S, ∃ z, (A z)ᵀ *ᵥ rowCode f c y = 0) :
    Library (Thin f (retain (2*g) r)) S (2^k) := by
  have hn := net_of_rank A (rowCode f c) (show (0:ℝ) < r+1 by positivity)
    (rowCode_energy _ _) (rankRadius_pos _ _) (kernel_precision _ _ k) hk (by
      intro t
      simpa only [Fintype.card_fin] using kerScore_power_rank (fun z => t • A z) (rowCode f c)
        (r+1) (kernelPower r g k) h₁ (fun i j => U.smul_mem t (ha i j)))
  exact (menu_of_net hg c hc A hr S hh hn).weaken (fun _ h => h) hk.le

end LogRank
