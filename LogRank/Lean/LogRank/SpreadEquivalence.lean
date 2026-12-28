module

public import LogRank.SpreadProtocol
public import LogRank.SpreadInflate

/-! The smallest simultaneous partition and the cost of a column extension agree on a logarithmic scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

variable {f : X → Y → Bool} {n : ℕ}

def Extended (f : X → Y → Bool) (n : ℕ) :=
  ∃ S : Finset (Word X), S.Nonempty ∧ labels f ⊆ S ∧ width S ≤ n ∧
    (sums S S).card ≤ n * S.card

theorem Divided.enlarge [Nonempty X] [Nonempty Y] (h : Divided f n) : Extended f n := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩ := h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hq : Fintype.card Q ≤ n := (Nat.le_mul_of_pos_left _
    (Fintype.card_pos_iff.mpr ⟨p x⟩)).trans hc
  refine ⟨envelope p u,⟨inflate p u (q y,0),include_env p u⟩,?_,
    (envelope_width p u).trans hc,(envelope_sum p u).trans (Nat.mul_le_mul_right _ hq)⟩
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  have hh : word f a = inflate p u (q a,fun i => v i a) := funext fun b => he b a
  rw [hh]
  exact include_env p u

omit [Fintype X] [Fintype Y] in
theorem Divided.mono {m : ℕ} (h : Divided f n) (hn : n ≤ m) : Divided f m := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩ := h
  exact ⟨P,Q,iP,iQ,p,q,u,v,hc.trans hn,he⟩

theorem Extended.split (h : Extended f n) : Divided f (n^516) := by
  obtain ⟨S,hs,hf,hr,hd⟩ := h
  obtain ⟨z,hz⟩ := hs
  have hn : 0 < n := Nat.pos_of_mul_pos_right
    ((card_pos.mpr ⟨z+z,in_sums hz hz⟩).trans_le hd)
  apply (divided ⟨z,hz⟩ hf hn hd).mono
  rw [pow_succ' n 515]
  exact Nat.mul_le_mul_right _ hr

theorem comparison [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (n : ℕ) :
    (Divided f n → Extended f n) ∧ (Extended f n → Divided f (n^516)) :=
  ⟨Divided.enlarge,Extended.split⟩

set_option exponentiation.threshold 600 in
theorem Extended.protocol (h : Extended f n) : detCommComplexity f ≤ 516 * height n + 4 := by
  apply h.split.protocol
  rw [Nat.mul_comm 516,pow_mul]
  exact Nat.pow_le_pow_left (lt_two_height _).le _

end LogRank.Spread
