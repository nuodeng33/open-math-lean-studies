module

public import LogRank.LayersBasisLower

/-! A distinguished sign converts products of exactly d labels
into a common sign times square-free monomials of degree at most d. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset

variable {X : Type} {n d : ℕ} {S : Finset (Fin n)} {v : Fin (n+1) → X → ℝ}

def twist (v : Fin (n+1) → X → ℝ) (i : Fin n) := v 0 * v i.succ

theorem twist_sign (hv : ∀ i, v i * v i = 1) (i : Fin n) :
    twist v i * twist v i = 1 := by
  rw [twist,mul_mul_mul_comm,hv,hv,one_mul]

def layer (v : Fin (n+1) → X → ℝ) (d : ℕ) : ListMap n X :=
  fun S => v 0 ^ d * mon (twist v) S

theorem layer_zero (v : Fin (n+1) → X → ℝ) : layer v 0 ∅ = 1 := by
  simp [layer,mon]

theorem layer_step (v : Fin (n+1) → X → ℝ) (S : Finset (Fin n)) (d : ℕ) :
    v 0 * layer v d S = layer v (d+1) S := by
  rw [layer,layer,pow_succ']
  exact (mul_assoc _ _ _).symm

private theorem step_aux (hv : ∀ i, v i * v i = 1) (S : Finset (Fin n)) (d : ℕ) (i : Fin n) :
    v i.succ * layer v d S = v 0 ^ (d+1) * (twist v i * mon (twist v) S) := by
  rw [layer,pow_succ,twist,mul_assoc (v 0 ^ d) (v 0),
    mul_assoc (v 0) (v i.succ),← mul_assoc (v 0) (v 0),hv,one_mul]
  ac_rfl

theorem layer_insert (hv : ∀ i, v i * v i = 1) {i : Fin n} (hi : i ∉ S) (d : ℕ) :
    v i.succ * layer v d S = layer v (d+1) (insert i S) := by
  rw [step_aux hv,layer,mon_insert _ hi]

theorem layer_erase (hv : ∀ i, v i * v i = 1) {i : Fin n} (hi : i ∈ S) (d : ℕ) :
    v i.succ * layer v d S = layer v (d+1) (S.erase i) := by
  rw [step_aux hv,layer,mon_erase (twist_sign hv) hi]

theorem layer_chosen (hv : ∀ i, v i * v i = 1) (d : ℕ) :
    chosen (layer v d) = chosen (mon (twist v)) := by
  exact chosen_scale (mon (twist v))
    (show v 0 ^ d * v 0 ^ d = 1 by rw [← mul_pow,hv,one_pow])

theorem layer_mem (hv : ∀ i, v i * v i = 1) (i : Fin (n+1)) (hs : S.card ≤ d) :
    v i * layer v d S ∈ generated (layer v (d+1)) (d+1) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [layer_step]
    exact Submodule.subset_span ⟨⟨S,mem_cut.mpr (Nat.le_succ_of_le hs)⟩,rfl⟩
  by_cases hj : j ∈ S
  · rw [layer_erase hv hj]
    exact Submodule.subset_span
      ⟨⟨S.erase j,mem_cut.mpr (Nat.le_succ_of_le (card_erase_le.trans hs))⟩,rfl⟩
  rw [layer_insert hv hj]
  exact Submodule.subset_span
    ⟨⟨insert j S,mem_cut.mpr ((card_insert_le _ _).trans (Nat.succ_le_succ hs))⟩,rfl⟩

end LogRank.Layers
