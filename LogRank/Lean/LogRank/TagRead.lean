module

public import LogRank.TagDot
public import LogRank.TagRect

/-! Reducing the limiting measurements to the original coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]

def residue (L θ : ℝ) (p : Key Z d → ℝ) := quad (-θ) (damp Z d L *ᵥ p)

theorem residue_eval {p : Key Z d → ℝ} (hp : DegreeLE p k) (hd : k+k ≤ d)
    (L θ : ℝ) (z : Z → ℝ) :
    Jet.eval z ⬝ᵥ residue L θ p = (Jet.eval (L⁻¹ • z) ⬝ᵥ p)^2 +
      -θ * (Jet.eval (L⁻¹ • z) ⬝ᵥ p) := by
  have hh : DegreeLE (damp Z d L *ᵥ p) k := by
    intro a ha
    rw [damp_apply,hp _ ha,mul_zero]
  rw [residue,quad_eval hh hd,raw_scale]

theorem residue_cont (Z : Type) [Fintype Z] (d : ℕ) (L θ : ℝ) :
    Continuous (residue (Z := Z) (d := d) L θ) := by
  have h : Continuous (fun p : Key Z d → ℝ => damp Z d L *ᵥ p) :=
    continuous_const.matrix_mulVec continuous_id
  exact (continuous_concat h h).add (h.const_smul (-θ))

theorem transfer_old {p : Key Z d → ℝ} {v : Key (Z ⊕ J) d → ℝ}
    (hv : DegreeLE v k) (hp : DegreeLE p k) (hd : k+k ≤ d)
    (hall : ∀ z : Z → ℝ, Jet.eval z ⬝ᵥ down v = Jet.eval z ⬝ᵥ p)
    (he : v = up J (down v)) (L θ : ℝ)
    (H : Op (Z ⊕ J) d) (hc : ∀ i, central (H.col i)) (s : ℕ) :
    Square.read H (residue L θ v) s =
      Square.read (downMat H) (residue L θ p) s := by
  funext y
  let r := fun z : Z ⊕ J → ℝ => fun i : Z => z (.inl i)
  have hsum (u : Fin s → Z ⊕ J → ℝ) :
      Jet.eval (0 + ∑ i, id (u i)) ⬝ᵥ residue L θ v =
        Jet.eval (0 + ∑ i, r (u i)) ⬝ᵥ residue L θ p := by
    have h (z : Z ⊕ J → ℝ) : Jet.eval (L⁻¹ • z) ⬝ᵥ v =
        Jet.eval (L⁻¹ • r z) ⬝ᵥ p := by
      conv_lhs => rhs; rw [he]
      rw [up_eval,← hall]
      rfl
    have hu : r (∑ i, id (u i)) = ∑ i, r (u i) := by
      funext j
      simp [r,Finset.sum_apply]
    rw [zero_add,zero_add,residue_eval hv hd,residue_eval hp hd,h,hu]
  have h := transport_sum id r downL (fun x => down_eval x) _ _ 0 0 hsum
    (fun i => H.col (y i)) (fun i => moment_span (hc (y i)))
  rw [eval_zero,eval_zero,one_mix,one_mix,dotProduct_comm _ (residue L θ v),
    dotProduct_comm _ (residue L θ p)] at h
  exact h

end LogRank.NilTest
