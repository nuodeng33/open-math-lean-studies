module

public import TR03.Arrangement
public import TR03.Tail
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Transferring the max-min over all principal submatrices at fixed complementary size. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {a t c : ℝ} {k m r : ℕ}

omit [Fintype ι] in
theorem grouped_pick {H : Sq ι} {A : Sq κ} {q : ι → Option κ}
    (hp : H.PosDef) (hp' : A.PosDef) (ha : 0 < a) (ht : 0 < t)
    (hf : (A - a • (1 : Sq κ)).PosSemidef)
    (hg : Grouped (t • H) A q a) (hm : m ≤ Fintype.card κ)
    (hc : ∀ T : Pick κ m, c ≤ invTrace A T.val) (J : Pick ι m) :
    t * c ≤ 5 * invTrace H J.val := by
  have h := pos_principal hp J.val
  have hm' : Fintype.card (↥J.val) = m := (Fintype.card_coe _).trans J.property
  have hu : Grouped (t • principal H J.val) A (fun i : J.val => q i.val) a :=
    hg.pull Subtype.val
  have hv := group_transfer (h.smul ht) hp' hf ha hu (hm'.le.trans hm)
    (c := c) (by rwa [hm'])
  rw [inverse_scaled h ht,trace_smul,smul_eq_mul] at hv
  have hw := mul_le_mul_of_nonneg_left hv ht.le
  rw [mul_left_comm t 5,mul_inv_cancel_left₀ ht.ne'] at hw
  exact hw

theorem grouped_x {p : ι → ℝ} {b : κ → ℝ}
    (hp : Positive p) (hb : Positive b) (ha : 0 < a) (ht : 0 < t)
    (hn : k + m = Fintype.card ι) (hu : r + m = Fintype.card κ)
    (h : ∀ V : Ortho κ, (gram b V - a • (1 : Sq κ)).PosSemidef ∧
      ∃ (U : Ortho ι) (q : ι → Option κ), Grouped (t • gram p U) (gram b V) q a) :
    t * x r (recip b) ≤ 5 * x k (recip p) := by
  obtain ⟨V,hV⟩ := (le_x_compl (recip_pos hb) hu _).mp le_rfl
  obtain ⟨hf,U,q,hq⟩ := h V
  rw [recip_recip] at hV
  rw [mul_comm 5,← div_le_iff₀ (by norm_num : (0:ℝ) < 5),le_x_compl (recip_pos hp) hn,
    recip_recip]
  refine ⟨U,fun J => (div_le_iff₀ (by norm_num : (0:ℝ)<5)).mpr ?_⟩
  rw [mul_comm _ 5]
  exact grouped_pick (gram_pos hp U) (gram_pos hb V) ha ht hf hq (by omega) hV J

theorem lifted_x {p : ι → ℝ} (hp : Positive p) (ha : 0 < a) {z : γ} (W : Flat z)
    (e : Space γ κ ν ≃ ι) (he : ∀ j, (Fintype.card γ : ℝ)*p (e (.inr j)) ≤ a)
    (hc : ∀ i, Flat.contrast z (p ∘ e) i ≤ a)
    (hn : k+m = Fintype.card ι) (hu : r+m = Fintype.card κ) :
    (Fintype.card γ : ℝ)*x r (recip (Flat.shifted z (p ∘ e) a)) ≤ 5*x k (recip p) := by
  have hb : Positive (Flat.shifted z (p ∘ e) a) :=
    fun i => add_pos (hp (e (.inl (z,i)))) ha
  have ht : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  refine grouped_x hp hb ha ht hn hu fun V => ⟨?_,?_⟩
  · unfold Flat.shifted
    rw [gram_add,add_sub_cancel_right]
    exact (gram_pos (l := Flat.topSpec z (p ∘ e)) (fun _ => hp _) V).posSemidef
  obtain ⟨U,hU⟩ := W.lift V e hp he hc
  exact ⟨U,_,hU⟩

end TR03
