module

public import LogRank.VineyardPrice
public import LogRank.VineyardTaylorJoint

/-! Directional derivatives and the cost of polynomial readouts at arbitrary centers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S : Finset X} {f : X → ℝ}

def size (D : ℕ) (F : Series I) : ℝ := ∑ n ∈ range (D+1), en (F n)

theorem size_nn (D : ℕ) (F : Series I) : 0 ≤ size D F :=
  sum_nonneg fun _ _ => en_nn _

def prediction (D : ℕ) (z : X → I → ℝ) (c : ℝ) (o : I → ℝ) (F : Series I) (x : X) :=
  c + value D F (z x - o)

theorem Prepared.translate [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) (ht : (1+2*θ)^D ≤ 4)
    (c : ℝ) {o : I → ℝ} (ho : en o ≤ 1) (F : Series I) :
    ∃ b : I → ℝ,
      (∀ v, HasDerivAt (fun s : ℝ => value D F (s • v - o)) (v ⬝ᵥ b) 0) ∧
      en b ≤ ((D:ℝ)+1)^3 * size D F ∧
      (Fintype.card X:ℝ) ≤
        27/8 * θ^4 * (en b + 256*((D:ℝ)+1)^5*size D F) * Fintype.card X +
        24*r * error S f (prediction D z c o F) := by
  obtain ⟨a,b,u,he,hd,hb,hu⟩ := taylor_joint D F ho z h.theta ht
  let B : Fin D → X → Unit → ℝ := fun _ _ _ => 1
  have hB : ∀ n x, en (B n x) ≤ 1 := by simp [B,en_sum]
  have hh : prediction D z c o F =
      fun x => c+a + z x ⬝ᵥ b + (tensor D θ z B *ᵥ u) x := by
    funext x
    rw [prediction,he]
    simp only [B,add_assoc]
  refine ⟨b,hd,hb,?_⟩
  rw [hh]
  apply (h.joint_price hf hB b u (c+a)).trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
  change en u ≤ 256*θ^2*((D:ℝ)+1)^5*size D F at hu
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg θ)]

theorem Prepared.polynomial [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) (ht : (1+2*θ)^D ≤ 4)
    (c : ℝ) {o : I → ℝ} (ho : en o ≤ 1) (F : Series I) :
    (Fintype.card X:ℝ) ≤ 868 * θ^4 * ((D:ℝ)+1)^5 * size D F * Fintype.card X +
      24*r * error S f (prediction D z c o F) := by
  obtain ⟨b,_,hb,he⟩ := h.translate hf ht c ho F
  apply he.trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
  have hm := hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (D:ℝ)+1) (by decide : 3 ≤ 5)) (size_nn D F))
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ θ^4),
    mul_nonneg (by positivity : 0 ≤ θ^4*((D:ℝ)+1)^5) (size_nn D F)]

theorem Prepared.exact_polynomial [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) (ht : (1+2*θ)^D ≤ 4)
    (c : ℝ) {o : I → ℝ} (ho : en o ≤ 1) (F : Series I)
    (he : ∀ x ∈ S, f x = c + value D F (z x-o)) :
    1 ≤ 868 * θ^4 * ((D:ℝ)+1)^5 * size D F := by
  have hz : error S f (prediction D z c o F) = 0 :=
    sum_eq_zero fun x hx => by rw [prediction,he x hx,sub_self]; norm_num
  have hh := h.polynomial hf ht c ho F
  rw [hz,mul_zero,add_zero] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card X:ℝ) by positivity)
  rwa [one_mul]

end LogRank.Vineyard
