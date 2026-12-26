module

public import NormalB.RationalSlice

/-! Degree N agrees exactly with the number of centered ordered solutions, both before and after eliminating the two free shifts. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB MvPolynomial ReflectionB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

structure CenterCount (x : Labels ℂ) : Prop where
  finite : Finite (rawFiber (target x))
  exact_count : Nat.card (rawFiber (target x)) = N
  reduced : Nat.card (reducedFiber (target x)) = N

theorem centered_degree :
    ∃ q : MP 31, q ≠ 0 ∧ ∀ x : Labels ℂ, aeval x q ≠ 0 → CenterCount x := by
  obtain ⟨p,hp,h⟩ := generic_degree
  obtain ⟨u,c,hc,hs⟩ := rational_slice hp
  refine ⟨restrict u c p,hs,fun x hx => ?_⟩
  rw [restrict_eval] at hx
  obtain ⟨hf,he⟩ := h _ hx
  let e := countEquiv (u:ℂ) (c:ℂ) (by exact_mod_cast hc) x
  have hd := (Nat.card_congr e).trans he
  exact ⟨Finite.of_equiv _ e.symm,hd,(Nat.card_congr (reduceFiber _).symm).trans hd⟩

lemma center_real_complex (u c : ℚ) (x : Labels ℝ) :
    up (vec (expand (u:ℝ) (c:ℝ) x)) =
      vec (expand (u:ℂ) (c:ℂ) (Complex.ofRealHom ∘ x)) := by
  funext i
  rw [up,Function.comp_apply,vec,vec,← Polynomial.coeff_map]
  rw [expand,expand,Polynomial.map_smul,Polynomial.map_taylor,target_map,
    map_ratCast,map_ratCast]

theorem centered_real :
    ∃ q : MP 31, q ≠ 0 ∧ ∀ x : Labels ℝ, aeval x q ≠ 0 →
      Finite (rawFiber (target x)) ∧
      Nat.card (rawFiber (target x)) % 2 = N % 2 ∧
      Nat.card (reducedFiber (target x)) % 2 = N % 2 := by
  obtain ⟨p,hp,h⟩ := generic_parity
  obtain ⟨u,c,hc,hs⟩ := rational_slice hp
  refine ⟨restrict u c p,hs,fun x hx => ?_⟩
  rw [restrict_eval] at hx
  obtain ⟨_,hf,_,he⟩ := h.2.2 _ hx
  let e := countEquiv (u:ℝ) (c:ℝ) (by exact_mod_cast hc) x
  have hd := Nat.card_congr e
  exact ⟨Finite.of_equiv _ e.symm,by rwa [hd],by rw [Nat.card_congr (reduceFiber _).symm,hd,he]⟩

end
end MultiplicationBudget.NormalB
