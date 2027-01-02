import RjBound
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace RankJump
open Submodule Module

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable {ι σ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Fintype σ]

structure Motion (p : Submodule K A) (z : A →ₗ[K] A →ₗ[K] B)
    (base dir : B →ₗ[K] K) : Prop where
  fixed : ∀ y ∈ p, ∀ x, base (z x y) = 0
  vary : ∀ x ∈ p, ∃ t, ∀ y, dir (z x y) + base (z t y) = 0

theorem zero_pair {p : Submodule K A} {z : A →ₗ[K] A →ₗ[K] B}
    {base dir : B →ₗ[K] K} (h : Motion p z base dir)
    (x : A) (hx : x ∈ p) (y : A) (hy : y ∈ p) : dir (z x y) = 0 := by
  obtain ⟨t,d⟩ := h.vary x hx
  simpa only [h.fixed y hy t,add_zero] using d y

theorem tangent_bound [FiniteDimensional K B] (p : Submodule K A) (z : A →ₗ[K] A →ₗ[K] B)
    [FiniteDimensional K (A ⧸ p)] {r : ℕ} (hr : finrank K (A ⧸ p) ≤ r)
    (k l : σ → ℕ) (hk : ∀ e, 2*r ≤ k e) (hl : ∀ e, 2*r ≤ l e)
    (base : B →ₗ[K] K) (w : Submodule K (B →ₗ[K] K))
    (move : ∀ d ∈ w, Motion p z base d)
    (a b : σ → Word ι → A) (v : σ → Word ι → B)
    (mul : ∀ e i j, wt i = k e → wt j = l e → z (a e i) (b e j) = v e (i+j))
    (fill : ∀ s : Submodule K B, (∀ e x, wt x = k e+l e → v e x ∈ s) → s = ⊤) :
    finrank K w ≤ Fintype.card σ * (2*r+1)^(Fintype.card ι) := by
  let q := span K {v | ∃ x ∈ p, ∃ y ∈ p, z x y = v}
  have cap := bound q p z hr k l hk hl
    (fun x hx y hy => subset_span ⟨x,hx,y,hy,rfl⟩) a b v mul fill
  have upper : w ≤ q.dualAnnihilator := by
    intro d hd
    have le : q ≤ LinearMap.ker d := by
      refine span_le.mpr ?_
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact zero_pair (move d hd) x hx y hy
    exact (Submodule.mem_dualAnnihilator d).mpr (fun _ hv => le hv)
  have eq : finrank K q.dualAnnihilator = finrank K (B ⧸ q) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq q
    have g := q.finrank_quotient_add_finrank
    omega
  exact (Submodule.finrank_mono upper).trans (eq.trans_le cap)

end RankJump
