module

public import LogRank.HelioAxis

/-! Turn a pair of finite slabs in spectral coordinates without a restriction on their order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

open Arc

theorem slab_rotation (z : Fin n → Coef Z d) (c : ℝ) (hz : ∀ k, central (z k)) :
    Rotation (Mica.slab kernel z c) (product Z d) :=
  Rotation.slab (U := kernel) (z := z) (fun k => kernel_rotation (hz k)) c

theorem exact_mask (f : I → ℕ) (i : ℕ) :
    exactBand f i = mask (univ.filter fun k => f k = i) := by
  unfold exactBand mask
  congr 1
  funext k
  simp [PairLaw.ind]

theorem band_turn (z : Fin n → Coef Z d) (c : ℝ) (hz : ∀ k, central (z k))
    (f : Key Z d → ℕ) (ha : 0 ≤ a) (hb : 0 < b)
    (hs : ∀ k, f k = i → (Sharp.axis (Mica.slab kernel z c)).d k ≤ a)
    (ht : ∀ k, f k = l → b ≤ (Sharp.axis (Mica.slab kernel z c)).d k) :
    let O := (Sharp.axis (Mica.slab kernel z c)).O
    Cost (Exchange.turn (exactBand f l * changeProduct O *
      kronecker (exactBand f i) (1 : Op Z d))) (8*a*b⁻¹) := by
  intro O
  rw [exact_mask,exact_mask]
  have h := (slab_rotation z c hz).axes
    (univ.filter fun k => f k = i) (univ.filter fun k => f k = l)
    ha hb (fun k hk => hs k (mem_filter.mp hk).2) (fun k hk => ht k (mem_filter.mp hk).2)
  exact h

end LogRank.Helio
