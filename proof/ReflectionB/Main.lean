module

public import ReflectionB.Derivative

/-! The real and complex point counts and Jacobian condition hold on the same open of ordinary labels. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter Topology
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

def Regular (w : Slots ℝ) :=
  HasStrictFDerivAt (translated w) (fderiv ℝ (translated w) 0) 0 ∧
  (LinearMap.toMatrix' (fderiv ℝ (translated w) 0).toLinearMap).det ≠ 0

theorem regular_of_sample (w : Slots ℝ) (h : (samples (up w)).det ≠ 0) : Regular w := by
  have hd : (samples w).det ≠ 0 := by
    intro e
    apply h
    rw [up,← samples_map,← RingHom.map_det,e,map_zero]
  rw [(strict w).2,Matrix.det_mul] at hd
  exact ⟨(strict w).1,right_ne_zero_of_mul hd⟩

structure Ordinary (x : Slots ℝ) : Prop where
  finite : Finite (Fiber (up x))
  count : Nat.card (Fiber (up x)) = N
  real_finite : Finite (Fiber x)
  parity : Nat.card (Fiber x) % 2 = N % 2
  nonsingular : ∀ w : Fiber x, Regular w.val

theorem ordinary_generic :
    ∃ p : MP 33, p ≠ 0 ∧ IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧
      Dense {x : Slots ℝ | aeval x p ≠ 0} ∧
      ∀ x : Slots ℝ, aeval x p ≠ 0 → Ordinary x := by
  obtain ⟨p,hp,h⟩ := generic_regular
  refine ⟨p,hp,(rational_dense hp).1,(rational_dense hp).2,fun x hx => ?_⟩
  have he : aeval (up x) p ≠ 0 := by
    rw [up,← Ultra.natural_eval]
    exact fun e => hx (Complex.ofReal_injective (e.trans (map_zero Complex.ofRealHom).symm))
  obtain ⟨hf,hn,hg⟩ := h _ he
  obtain ⟨_,hr,_,hk⟩ := from_geometric hf hn
  exact ⟨hf,hn,hr,hk,fun w => regular_of_sample w.val (hg (descend x w).val)⟩

lemma Ordinary.ten {x : Slots ℝ} (o : Ordinary x) (h : Even N)
    (nine : 9 ≤ Nat.card (Fiber x)) : 10 ≤ Nat.card (Fiber x) := by
  have hp := o.parity
  rw [Nat.even_iff] at h
  omega

lemma Ordinary.two {x : Slots ℝ} (o : Ordinary x) (h : Even N)
    (p : Fiber x) : ∃ q : Fiber x, q ≠ p := by
  by_contra! no
  let e : Fiber x ≃ Unit :=
    ⟨fun _ => (),fun _ => p,fun q => (no q).symm,by intro u;cases u;rfl⟩
  have hp := o.parity
  rw [Nat.card_congr e,show Nat.card Unit = 1 by simp] at hp
  rw [Nat.even_iff] at h
  omega

end
end MultiplicationBudget.ReflectionB
