module

public import LogRank.VineyardObstruction

/-! One error budget for every affine Boolean trace, including nonlinear features chosen afterwards. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S : Finset X} {H : Matrix X J ℝ} {f : X → ℝ}

private theorem weaken {N k E L L' : ℝ} (hk : 1 ≤ k) (hn : 0 ≤ N) (he : 0 ≤ E)
    (hl : L ≤ L') (h : N*k ≤ 3*(L*(N*k)+E)) :
    N ≤ 3*(L'*N+E) := by
  have hk' : 0 < k := by linarith
  apply le_of_mul_le_mul_right _ hk'
  linarith only [h,mul_le_mul_of_nonneg_right hl (mul_nonneg hn hk'.le),
    le_mul_of_one_le_right he hk]

theorem Prepared.price [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f)
    (hh : ∀ x y, |(H*Hᵀ) x y| ≤ envelope D θ z x y)
    (a : I → ℝ) (u : J → ℝ) (c : ℝ) :
    (Fintype.card X:ℝ) ≤ 27/8 * (θ^4*en a + θ^2*en u) * Fintype.card X +
      24*r * error S f (fun x => c + z x ⬝ᵥ a + (H *ᵥ u) x) := by
  obtain ⟨T,ht,he,hw⟩ := hf.away c
  have hk : 1 ≤ loss z S T := by
    rw [loss,le_sub_iff_add_le,add_comm]
    exact_mod_cast he.decrease
  have hl := add_le_add (le_refl (9/8*θ^4*en a))
    (mul_le_mul_of_nonneg_right (min_le_left (9/8 * θ^2) (√(32 / loss z S T))) (en_nn u))
  have hr := h.pos
  exact (weaken hk (by positivity) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)) hl
    (h.robust ht he hh a u c hw)).trans_eq (by unfold error; ring)

theorem Prepared.joint_price [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) {B : Fin D → X → J → ℝ} (hb : ∀ n x, en (B n x) ≤ 1)
    (a : I → ℝ) (u : Joint I J D → ℝ) (c : ℝ) :
    (Fintype.card X:ℝ) ≤ 27/8 * (θ^4*en a + θ^2*en u) * Fintype.card X +
      24*r * error S f (fun x => c + z x ⬝ᵥ a + (tensor D θ z B *ᵥ u) x) :=
  h.price (H := tensor D θ z B) hf (tensor_dom hb) a u c

theorem Prepared.exact_price [Nonempty X] (h : Prepared z D r θ S)
    (hf : Trace z S f) {B : Fin D → X → J → ℝ} (hb : ∀ n x, en (B n x) ≤ 1)
    (a : I → ℝ) (u : Joint I J D → ℝ) (c : ℝ)
    (hp : ∀ x ∈ S, f x = c + z x ⬝ᵥ a + (tensor D θ z B *ᵥ u) x) :
    8/27 ≤ θ^4*en a + θ^2*en u := by
  have he : error S f (fun x => c + z x ⬝ᵥ a + (tensor D θ z B *ᵥ u) x) = 0 :=
    sum_eq_zero fun x hx => by rw [hp x hx,sub_self]; norm_num
  have hw := h.joint_price hf hb a u c
  rw [he,mul_zero,add_zero] at hw
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card X:ℝ) by positivity)
  linarith only [hw]

end LogRank.Vineyard
