import ParityRecord

/-! Localized tails form a null set even if the full update derivative is
    singular at the endpoint. One training tie is enough. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Set Filter MeasureTheory
open scoped Topology
attribute [local instance] netHaar

theorem slim_gate {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {S : State} (hf : ∀ n, |a (Z η (n+1) S)| ≤ rate * |a (Z η n S)|)
    {i : Site} (ht : Tendsto (fun n => g (u (Z η n S)) i) atTop (𝓝 0)) (k : ℕ) :
    (capacity:ℝ)^k * |g (u (Z η k S)) i| ≤ 2 * |a S| := by
  let G (n : ℕ) := |g (u (Z η n S)) i|
  let A (n : ℕ) := |a (Z η n S)|
  have hm : Monotone (fun n => G n - 2*A n) := by
    apply monotone_nat_of_le_succ
    intro n
    have hx := step_cap he he' (Z η n S) i
    rw [←zstep η S n,abs_sub_comm] at hx
    have hz := abs_add_le (g (u (Z η n S)) i-g (u (Z η (n+1) S)) i) (g (u (Z η (n+1) S)) i)
    rw [sub_add_cancel] at hz
    dsimp only [G,A]
    linarith [hf n, mul_le_mul_of_nonneg_right rate_le (abs_nonneg (a (Z η n S)))]
  have h0 : G k - 2*A k ≤ 0 := by
    apply ge_of_tendsto (f:=G) (by simpa [G] using ht.abs)
    filter_upwards [eventually_ge_atTop k] with m hm'
    have hl : G k - 2*A k ≤ G m - 2*A m := hm hm'
    linarith [show 0 ≤ A m from abs_nonneg _]
  have hp : 0 < (capacity:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) capacity_ge)
  have hh : (capacity:ℝ)^k*A k ≤ |a S| := by
    clear h0
    induction k with
    | zero => rw [pow_zero,one_mul];exact le_rfl
    | succ k ih =>
      rw [pow_succ,mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := hf k
      rw [rate,one_div,←div_eq_inv_mul,le_div_iff₀ hp,mul_comm] at h
      exact h
  have h := mul_le_mul_of_nonneg_left h0 (pow_nonneg hp.le k)
  change (capacity:ℝ)^k * G k ≤ _
  linarith

def Zone (η : ℝ) (B : Set State) (i : Site) (R : ℝ) := {S : State |
    (∀ n, Z η n S ∈ B) ∧ (∀ n, ‖Z η n S‖ ≤ R) ∧
    (∀ n, |a (Z η (n+1) S)| ≤ rate * |a (Z η n S)|) ∧
    Tendsto (fun n => g (u (Z η n S)) i) atTop (𝓝 0)}

theorem zone_null {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {B : Set State} (hb : LocalCone η B) (hshort : ShortMasks B) (i : Site) (R : ℝ) (hr : 0 ≤ R) :
    volume (Zone η B i R) = 0 := by
  let v : State := fun _ => (0,4*R+1,0,0)
  let f := fun S : State => g (u S) i
  have hv (X : State) (t : ℝ) : f (t • v + X) = t*(4*R+1) + f X := by
    simp only [f,u,g,gate,Pi.add_apply,Pi.smul_apply,v,Prod.smul_mk,
      smul_eq_mul,Prod.fst_add,Prod.snd_add]
    ring
  obtain ⟨code,hcode⟩ := hshort
  let marks (n : ℕ) (X : State) (j : Fin n) := code (Z η j X)
  apply Packing.null volume f (by unfold f u g gate; fun_prop) v _ hv R (2*R)
    (by linarith) (by linarith) marks (record η)
  · intro n X hx Y hy hh
    apply inv_word hb hx.1 hy.1
    funext j
    exact hcode _ (hx.1 j) _ (hy.1 j) (congrFun hh j)
  · intro n X hx
    exact record_bound hx.2.1 n
  · intro n X hx
    have h := slim_gate he he' hx.2.2.1 hx.2.2.2 n
    have hz : |a X| ≤ R := (a_le (Z η 0 X)).trans (hx.2.1 0)
    unfold capacity at h
    exact h.trans (by linarith)

end MAIS.CoinLine.Parity
