import RealSamples
import RealSigns
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrderWindow

variable {S : Finset ℝ} {T : Finset ℕ}

theorem alternating_separates (h0 : (0 : ℝ) ∉ S) (ht : Alternates T)
    (hc : T.card ≤ S.card) : Separates S T := by
  intro P hs h
  by_contra hp
  let Q := sampled P.support (fun k => (-1 : ℝ)^k * P.coeff k)
  have hq (k : ℕ) : Q.coeff k = (-1 : ℝ)^k * P.coeff k := by
    rw [show Q = _ from rfl,sampled_coeff]
    split
    · rfl
    next hk => simp [notMem_support_iff.mp hk]
  have hf (x : ℝ) : Q.eval x = P.eval (-x) := by
    unfold Q
    rw [sampled_eval,Polynomial.eval_eq_sum]
    unfold Polynomial.sum
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow]
    ring
  have hne : Q ≠ 0 := by
    intro hz
    apply hp
    ext k
    simpa [hz] using (hq k).symm
  have low := count_signed S P Q hp hne h0 h hf
  exact (sign_bound ht P Q hp hs hq).not_ge (hc.trans low)

def sparseMap (S : Finset ℝ) (T : Finset ℕ) : (T → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v x := ∑ k : T, v k * (x : ℝ)^(k : ℕ)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c v := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

/-- Interpolation with exactly the permitted powers, for arbitrary labels
on the known set of frequencies. Works for the empty set too. -/
theorem interpolate_set (hc : T.card = S.card) (h : Separates S T) (v : ℝ → ℝ) :
    ∃ u : ℕ → ℝ, ∀ x ∈ S, (∑ k ∈ T, u k * x^k) = v x := by
  let lift := fun (u : T → ℝ) (k : ℕ) => if hk : k ∈ T then u ⟨k,hk⟩ else 0
  have hz (u : T → ℝ) (x : S) :
      (∑ k ∈ T, lift u k * (x : ℝ)^k) = sparseMap S T u x := by
    rw [← sum_attach T]
    change (∑ k : T, lift u k.val * x.val^k.val) = ∑ k : T, u k * x.val^k.val
    exact sum_congr rfl fun k _ => by simp [lift,k.property]
  have inj : Function.Injective (sparseMap S T) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have he : sampled T (lift u) = 0 := by
      apply h _ (sampled_sub _ _)
      intro x hx
      rw [sampled_eval,hz u ⟨x,hx⟩,hu]
      rfl
    funext k
    have hk := congrArg (fun P : Polynomial ℝ => P.coeff k.val) he
    simpa [sampled_coeff,lift,k.property] using hk
  have hd : Module.finrank ℝ (T → ℝ) = Module.finrank ℝ (S → ℝ) := by
    simp only [Module.finrank_pi,Fintype.card_coe,hc]
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj
    (fun x : S => v x)
  exact ⟨lift u, fun x hx => (hz u ⟨x,hx⟩).trans (congrFun hu ⟨x,hx⟩)⟩

end OrderWindow
end
