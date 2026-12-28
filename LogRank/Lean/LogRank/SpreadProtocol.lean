module

public import LogRank.SpreadDivide

/-! Converting a rank-one block description into a protocol in the original bit model. -/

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

def finalBits (u : X → ZMod 2) (v : Y → ZMod 2) : Protocol X Y :=
  .sendLeft (fun x => decide (u x = 1)) fun b =>
    .sendRight (fun y => decide (Translates.value b + v y = 1)) Protocol.leaf

omit [Fintype X] [Fintype Y] in
theorem final_eval (u : X → ZMod 2) (v : Y → ZMod 2) (x : X) (y : Y) :
    Translates.value ((finalBits u v).eval x y) = u x + v y := by
  exact (show ∀ a b : ZMod 2, Translates.value
    (decide (Translates.value (decide (a=1))+b=1)) = a+b by decide) _ _

theorem two_headers {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (he : m*n ≤ 2^t) :
    height m + (height n + 2) ≤ t + 4 := by
  have hh : 2 ^ (Nat.log 2 m + Nat.log 2 n) ≤ 2^t := by
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 hm.ne')
      (Nat.pow_log_le_self 2 hn.ne')).trans he
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  unfold height
  omega

omit [Fintype X] [Fintype Y] in
theorem Divided.protocol {f : X → Y → Bool} {n t : ℕ}
    (h : Divided f n) (hn : n ≤ 2^t) : detCommComplexity f ≤ t+4 := by
  apply Computes.cost_le
  rcases isEmpty_or_nonempty X with hx|hx
  · exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  rcases isEmpty_or_nonempty Y with hy|hy
  · exact ⟨.leaf false,funext fun _ => funext fun y => isEmptyElim y,Nat.zero_le _⟩
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,hf⟩ := h
  have hP : Nonempty P := hx.map p
  have hQ : Nonempty Q := hy.map q
  have step (a : P) := sendRight (lt_two_height (Fintype.card Q)).le q
    (fun b => finalBits (fun x => u x b) (v a)) (d := 2) (fun _ => le_rfl)
  choose g hg he using step
  obtain ⟨U,hu,hg'⟩ := sendLeft (lt_two_height (Fintype.card P)).le p g hg
  refine ⟨U,?_,hu.trans (two_headers Fintype.card_pos Fintype.card_pos (hc.trans hn))⟩
  funext x y
  apply Translates.value_injective
  rw [hg',he,final_eval]
  exact (hf x y).symm

set_option exponentiation.threshold 600 in
theorem protocol_bound {f : X → Y → Bool} {S : Finset (Word X)} {K : ℕ}
    (hs : S.Nonempty) (hf : labels f ⊆ S)
    (hk : 0 < K) (hd : (sums S S).card ≤ K*S.card) :
    detCommComplexity f ≤ height (width S) + 515 * height K + 4 := by
  apply (divided hs hf hk hd).protocol
  rw [pow_add,Nat.mul_comm 515,pow_mul]
  exact Nat.mul_le_mul (lt_two_height _).le (Nat.pow_le_pow_left (lt_two_height _).le _)

end LogRank.Spread
