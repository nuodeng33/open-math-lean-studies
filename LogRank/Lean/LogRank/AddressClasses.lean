module

public import LogRank.ProfileSize

/-! Convert a full dictionary rank bound into a coloring bound.
A color class is a clique, with the diagonal included. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

open Profile
variable [Fintype X] [Fintype Q] {R k : ℕ}

def Clusters (g : X → X → Bool) (k : ℕ) : Prop :=
  ∃ p : X → Fin k, ∀ x y, p x = p y → g x y = true

omit [Fintype X] in
theorem Clusters.mono (h : Clusters g m) (hm : m ≤ k) : Clusters g k := by
  obtain ⟨p,hp⟩ := h
  exact ⟨fun x => Fin.castLE hm (p x),fun x y he => hp x y ((Fin.castLEEmb hm).injective he)⟩

omit [Fintype I] [DecidableEq I] [DecidableEq Q] [Fintype Q] [Fintype X] in
theorem side_consistent (c : Fin m → Cut a f) (hf : f ∅ = true) :
    Consistent (fun x i b => InSide (c i) x b) := by
  intro x i b e h₁ h₂
  cases b <;> cases e
  · rfl
  · exact False.elim (disjoint_sides hf _ _ h₁ h₂)
  · exact False.elim (disjoint_sides hf _ _ h₂ h₁)
  rfl

theorem free_set (c : Fin m → Cut a f) (hf : f ∅ = true) (D : Finset (Fin m))
    (h : Shattered (fun x i b => InSide (c i) x b) univ D) :
    D.card ≤ height (bitMatrix (full f a)).rank ^ 2 := by
  let l := D.orderEmbOfFin rfl
  have he : Free (fun i => c (l i)) := by
    choose v hv using fun z : Cube D.card => h (Function.extend l z (fun _ => false))
    refine ⟨v,fun z i => ?_⟩
    have hh := (hv z).2 _ (orderEmbOfFin_mem D rfl i)
    rw [l.injective.extend_apply] at hh
    exact hh
  exact he.bound hf

theorem class_price (hm : m ≤ (r+1)^2) (hr : r ≤ R) :
    (m+1)^(height (m+1)*height r^2+1) ≤ 2^(30*height R^4) := by
  have hh := height_pos R
  have hx : height (m+1) ≤ 5*height R := by
    have ht := height_mono (hm.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hr) 2))
    have hu := Dilute.height_power (Nat.succ_pos R) (by decide : 0 < 2)
    have := height_succ m
    have hR : height R.succ ≤ height R+1 := height_succ R
    omega
  apply (Nat.pow_le_pow_left (lt_two_height (m+1)).le _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul hx (Nat.add_le_add_right
    (Nat.mul_le_mul hx (Nat.pow_le_pow_left (height_mono hr) 2)) 1)).trans
  nlinarith only [show height R ≤ height R^4 from by
    simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 4)]

theorem Rule.clusters (h : Rule g f a) (hr : (bitMatrix (full f a)).rank ≤ R) :
    Clusters g (2^(30*height R^4)) := by
  obtain ⟨m,hm,c,he⟩ := h.compress
  obtain ⟨p,hp⟩ := color_vc (side_consistent c h.1) (free_set c h.1)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α :=
    Code m (height (m+1)*height (bitMatrix (full f a)).rank^2+1))
    (β := Fin (2^(30*height R^4))) (by
      rw [code_size,Fintype.card_fin]
      exact class_price hm hr)
  refine ⟨fun x => l (p x),fun x y hh => ?_⟩
  by_contra! hz
  obtain ⟨i,hx,hy⟩ := he x y (by simpa using hz)
  have hb := hp x (mem_univ _) y (mem_univ _) (l.injective hh) i false true hx hy
  contradiction

end LogRank.Address
