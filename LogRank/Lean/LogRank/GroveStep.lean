module

public import LogRank.GroveBessel

/-! Repeatedly discard the neighbors of one violating vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


variable {P : Finset X → (H → ℝ) → Prop} {Q : Matrix Z H ℝ} {a : ℝ}

structure Strip (U : Finset X) (ε η : ℝ) (P : Finset X → (H → ℝ) → Prop)
    (Q : Matrix Z H ℝ) (a : ℝ) (n : ℕ) (V : Finset X) (w : ℕ → H → ℝ) : Prop where
  sub : V ⊆ U
  size : (U.card:ℝ) - V.card ≤ n * ε
  unit : ∀ i < n, en (w i) ≤ 1
  bad : ∀ i < n, a < test Q (w i)
  pair : ∀ i < n, ∀ j < i, |w i ⬝ᵥ w j| ≤ η
  future : ∀ u, P V u → ∀ i < n, |u ⬝ᵥ w i| ≤ η

def Cuts (U : Finset X) (ε η : ℝ) (P : Finset X → (H → ℝ) → Prop) : Prop :=
  ∀ V ⊆ U, ∀ u, P V u → en u ≤ 1 ∧
    ∃ W ⊆ V, (V.card:ℝ) - W.card ≤ ε ∧ ∀ v, P W v → |v ⬝ᵥ u| ≤ η

theorem grow (hp : Cuts U ε η P)
    (hm : ∀ V ⊆ U, ∀ W ⊆ V, ∀ u, P W u → P V u)
    (hn : ∀ V ⊆ U, (U.card:ℝ) - V.card ≤ b * ε → ∃ u, P V u ∧ a < test Q u)
    (he : 0 ≤ ε) (hnn : n ≤ b) :
    ∃ V w, Strip U ε η P Q a n V w := by
  induction n with
  | zero =>
    refine ⟨U,0,Subset.rfl,by simp,?_,?_,?_,?_⟩ <;> intros <;> omega
  | succ n ih =>
    have hnb := Nat.le_of_succ_le hnn
    obtain ⟨V,w,h⟩ := ih hnb
    obtain ⟨u,hu,hq⟩ := hn V h.sub (h.size.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnb) he))
    obtain ⟨h₁,W,hw,hd,hp'⟩ := hp V h.sub u hu
    let w' := Function.update w n u
    have h0 (i) (hi : i < n) : w' i = w i := Function.update_of_ne hi.ne _ _
    have h1 : w' n = u := Function.update_self _ _ _
    refine ⟨W,w',hw.trans h.sub,?_,?_,?_,?_,?_⟩
    · rw [Nat.cast_succ]
      linarith only [h.size,hd]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · rw [h0 _ h']; exact h.unit _ h'
      rw [h1]; exact h₁
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · rw [h0 _ h']; exact h.bad _ h'
      rw [h1]; exact hq
    · intro i hi j hj
      rw [h0 j (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · rw [h0 _ h']; exact h.pair _ h' _ hj
      rw [h1]; exact h.future u hu _ hj
    · intro v hv i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · rw [h0 _ h']; exact h.future v (hm _ h.sub _ hw _ hv) _ h'
      rw [h1]; exact hp' v hv

end LogRank.Grove
