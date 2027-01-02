import RjPivot
import RjShell

noncomputable section
namespace RankJump
open Submodule Module

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable {σ : Type} [LinearOrder σ]

theorem inside (q : Submodule K B) (a : σ → A) (s : Finset σ)
    {x : σ} {u : A} (hu : u ∈ prior K a s x) (f : A →ₗ[K] B)
    (h : ∀ y ∈ s, y < x → f (a y) ∈ q) : f u ∈ q := by
  have l : prior K a s x ≤ comap f q := by
    refine span_le.mpr ?_
    rintro _ ⟨y,⟨hy,g⟩,rfl⟩
    exact h y hy g
  exact l hu

theorem pair (q : Submodule K B) (p : Submodule K A) (z : A →ₗ[K] A →ₗ[K] B)
    (prod : ∀ x ∈ p, ∀ y ∈ p, z x y ∈ q)
    (a b : σ → A) (s t : Finset σ) {x y : σ} {u v : A}
    (hu : u ∈ prior K a s x) (hv : v ∈ prior K b t y)
    (pu : a x - u ∈ p) (pv : b y - v ∈ p)
    (left : ∀ i ∈ s, i < x → z (a i) (b y) ∈ q)
    (right : ∀ j ∈ t, j < y → z (a x) (b j) ∈ q)
    (both : ∀ i ∈ s, i < x → ∀ j ∈ t, j < y → z (a i) (b j) ∈ q) :
    z (a x) (b y) ∈ q := by
  have A₀ : z u (b y) ∈ q := inside q a s hu (z.flip (b y)) left
  have B₀ : z (a x) v ∈ q := inside q b t hv (z (a x)) right
  have C₀ : z u v ∈ q := inside q a s hu (z.flip v)
    (fun i hi l => inside q b t hv (z (a i)) (both i hi l))
  have m := prod _ pu _ pv
  rw [map_sub z, LinearMap.sub_apply, map_sub, map_sub] at m
  have n := q.add_mem m (q.sub_mem A₀ C₀)
  rw [sub_add_cancel] at n
  simpa using q.add_mem n B₀

end RankJump
