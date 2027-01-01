module

public import LogRank.RillEndTerminal

/-! Clip each nonempty table, extract the rectangle, and pay the protocol cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {n r B p s : ℕ}

private theorem lift_size {x y z b j : ℕ} (hx : x ≤ 2*y)
    (hy : y ≤ 2^(b^j)*z) (hb : b ≤ B) : x ≤ 2^(B^j+1)*z := by
  rw [pow_succ',mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ (hy.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hb _)))))

private theorem blocks (h : ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] (f : X → Y → Bool), (commMatrix f).rank ≤ r →
    Price (Paths.signed f) (2*√((r:ℝ)+1)) → ∃ b, b ≤ B ∧ Ready n r b f) :
    Asym.Blocks (B^(energy n+42)+1) (B^(energy n+42)+1) r := by
  intro X Y _ _ _ _ f hf
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed f) (by positivity) (Tuned.trace hf)
  have hU : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hV : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  let _ := hU.to_subtype
  let _ := hV.to_subtype
  let g := fun i : ↥U => fun j : ↥V => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hf
  obtain ⟨b,hb,hg'⟩ := h _ _ g hg hp
  obtain ⟨S,T,c,hS,hT,he⟩ := hg'.rectangle hg
  rw [Fintype.card_coe] at hS hT
  refine ⟨ambient S,ambient T,c,?_,?_,?_⟩
  · rw [stable_ambient_card]
    exact lift_size hu hS hb
  · rw [stable_ambient_card]
    exact lift_size hv hT hb
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_ambient.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_ambient.mp hy
  exact he i hi j hj

private theorem rank_cap (h : Parameters p s B) (hp : input n ≤ p)
    (hr : r+1 ≤ B^(input n*p)) : r+1 ≤ 2^(B^3) := by
  have hs : p ≤ B := le_trans (by have := h.scale;omega : p ≤ s) h.param
  apply hr.trans
  calc
    _ ≤ (2^B)^(B*B) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul (hp.trans hs) hs))
    _ = _ := by rw [← pow_mul]; ring

private theorem room (n : ℕ) : 3+(energy n+42)+1 ≤ output n := by
  unfold energy output
  nlinarith only [Nat.zero_le n]

theorem Before.discrete (h : Before n) :
    ∃ m, ∀ p s B : ℕ, m ≤ p → Parameters p s B →
      ∀ r, r+1 ≤ B^(input n*p) →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ B^(output n) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨max m (input n),?_⟩
  intro p s B hp hc r hr X Y _ _ f hf
  obtain ⟨hm',hn⟩ := max_le_iff.mp hp
  obtain ⟨P,he,h₁,h₂,hd⟩ := Asym.Blocks.protocol (blocks (hm p s B hm' hc r hr)) hf
  apply Computes.cost_le
  exact ⟨P,he,hd.trans ((Nat.add_le_add h₁ h₂).trans
    (Precision.protocol_bound (m := energy n+42) (n := energy n+42)
      (Ribbon.high hc) (rank_cap hc hn hr) le_rfl (by omega) (room n)))⟩

end LogRank.RillRun
