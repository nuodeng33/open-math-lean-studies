module

public import LogRank.MicaTrace
public import LogRank.JadeCombined
public import LogRank.FlintFilter

/-! Every chosen sample and all of its suffixes are certified by the original projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

theorem ray_target (ht : Jade.Target P ε u) (hj : j ≤ N)
    (ha : Jade.Active h j ε η) (w : Ray u N j) :
    Jade.Target P η (down Z h *ᵥ w.val) := by
  obtain ⟨C,hC,hc⟩ := Arc.G_origin u hj
  rw [Brook.amp_pow] at hc
  have hs := Jade.suits ht.symm ht.close hC (Arc.G_short u N j) hc ha
  obtain ⟨hx,_,_⟩ := hs _ w.property.1
  rwa [w.property.2] at hx

theorem legal_atom (ht : Jade.Target P ε u) (hj : j ≤ N)
    (ha : Jade.Active h j ε η) (w : Ray u N j) :
    Cost ((down Z h - P * down Z h) * atom w) (η^2*((4:ℝ)^h)^2) := by
  rw [atom,Matrix.sub_mul,Matrix.mul_assoc,Fold.down_kernel,← Matrix.mul_assoc,
    ← Matrix.sub_mul]
  exact (ray_target ht hj ha w).close.comp up_cost (sq_nonneg _)

theorem legal_slab (ht : Jade.Target P ε u) (hj : j ≤ N)
    (ha : Jade.Active h j ε η) (z : Fin n → Ray u N j)
    (hr : 0 ≤ R) (hx : (n:ℝ)*a^2 ≤ R) :
    Cost (down Z h * slab atom z a - P * (down Z h * slab atom z a))
      (R * (η^2*((4:ℝ)^h)^2)) := by
  rw [← Matrix.mul_assoc,← Matrix.sub_mul]
  exact defect_cap (legal_atom ht hj ha) (by positivity) hr hx z

end LogRank.Mica
