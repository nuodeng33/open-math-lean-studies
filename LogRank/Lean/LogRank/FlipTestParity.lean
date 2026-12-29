module

public import LogRank.FlipTestMinor

/-! Count binary profiles of an arbitrary mask, including masks defined by signed real differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open Translates

def parity (F : X → Y → Bool) := Matrix.of fun x y => value (F x y)

variable [Fintype X] [Fintype Y]

theorem cost_change (F G : X → Y → Bool) :
    (parity (fun x y => F x y ^^ G x y)).rank ≤ (commMatrix F - commMatrix G).rank := by
  let M : Matrix X Y ℤ :=
    Matrix.of fun x y => (if F x y then (1:ℤ) else 0) - (if G x y then 1 else 0)
  have he : M.map (Int.castRingHom ℝ) = commMatrix F - commMatrix G := by
    rw [matrix_eq,matrix_eq]
    ext x y
    cases hx : F x y <;> cases hy : G x y <;> simp [M,hx,hy]
  have ht : M.map (Int.castRingHom (ZMod 2)) = parity (fun x y => F x y ^^ G x y) := by
    ext x y
    rw [Matrix.map_apply]
    simp only [M,Matrix.of_apply,parity]
    cases F x y <;> cases G x y <;> decide
  rw [← he,← ht]
  exact reduce_rank M

theorem parity_bound (F : X → Y → Bool) :
    (parity F).rank ≤ (commMatrix F).rank := by
  let M : Matrix X Y ℤ := Matrix.of fun x y => if F x y then (1:ℤ) else 0
  have he : M.map (Int.castRingHom ℝ) = commMatrix F := by
    rw [matrix_eq]
    ext x y
    simp [M,apply_ite]
  have ht : M.map (Int.castRingHom (ZMod 2)) = parity F := by
    ext x y
    simp [M,parity,value,apply_ite]
  rw [← he,← ht]
  exact reduce_rank M

theorem parity_rows (F : X → Y → Bool) :
    Fintype.card (Set.range F) ≤ 2^(parity F).rank := by
  obtain ⟨c,_,he⟩ := columns (parity F)
  let g (x : Set.range F) (i : Fin (parity F).rank) := x.val (c i)
  have hg : Function.Injective g := by
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
    let K := ZMod 2
    let L : (X → K) →ₗ[K] K := (LinearMap.proj x : (X → K) →ₗ[K] K) - (LinearMap.proj y : (X → K) →ₗ[K] K)
    have hh : Submodule.span K (Set.range (parity F).col) ≤ L.ker := by
      rw [← he]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact sub_eq_zero.mpr (congrArg value (show F x (c i) = F y (c i) from congrFun h i))
    apply Subtype.ext
    funext z
    apply value_injective
    exact sub_eq_zero.mp (hh (Submodule.subset_span (Set.mem_range_self z)))
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective g hg

end LogRank.FlipTest
