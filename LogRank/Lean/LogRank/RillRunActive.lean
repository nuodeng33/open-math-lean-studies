module

public import LogRank.RillRunInitial
public import LogRank.RillRunIteration

/-! Bound the active width and the cost of all selections before extraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L : ℕ}
    {f : X → Y → Bool} {c : ℝ}

namespace Plan

variable (h : Plan n p s B k L c)
include h

theorem letters (hj : j ≤ rounds n*p) :
    charge n B j * (grades n^j*k) ≤ B^5 := by
  have hk : k ≤ B := by have := h.cap;omega
  have hn := h.large
  have hg := grades_large hn
  have hs : (2*n^2*grades n)^j ≤ B := (Nat.pow_le_pow_right (by positivity) hj).trans h.wide
  apply le_trans _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left (B^3) hk) hs |>.trans_eq (by rw [← pow_succ,← pow_succ]))
  rw [charge,mul_pow (2*n^2) (grades n)]
  exact le_of_eq (by ring)

theorem alphabet (hj : j ≤ rounds n*p)
    (hd : d ≤ B^(charge n B j*(grades n^j*k))) : d ≤ 2^(B^6) := by
  apply hd.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul,show B^6 = B*B^5 by rw [pow_succ']]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (h.letters hj))

theorem small_rank (hr : r+1 ≤ B^k) : r+1 ≤ 2^(B^3) := by
  have hb := h.toParameters.lo
  have hk : k ≤ B := by have := h.cap;omega
  apply hr.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B))

variable [Fintype Y] [Nonempty Y]

theorem marks {U : X → Finset Y}
    (hj : j ≤ rounds n*p) (ht : Ribbon.Counts (B^tally n) (2*k*j) (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(B^(energy n+38))*(U i).card := by
  have hx := (ht i).2.2
  rw [card_univ] at hx
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.calls hj))
    (by positivity : 0 ≤ ((↑(B^tally n):ℝ))^131)
  have hh := hx.trans he
  rw [Nat.cast_pow,← pow_mul,← pow_succ'] at hh
  have hb := h.toParameters.lo
  have hc := hh.trans (Rounds.budget_log hb (tally_bounds n).2)
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hc
  exact_mod_cast hc

theorem ready [Fintype X] (hi : Grade.RillCap.Inverse n)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(capacity n*p))
    (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) : Ready n r B f := by
  have hsched := Run.schedule h.large p
  obtain ⟨d,z,hz⟩ := RillRun.start h hf hr hp le_rfl
  have hb := h.toParameters.lo
  have hh : r+1 ≤ B^k := hr.trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_right p (capacity_le n)).trans_eq h.count.symm))
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hh)
  have hj : duration n p ≤ rounds n*p := by
    unfold duration rounds
    have := h.many
    ring_nf
    omega
  have hl := h.length hj
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ :=
    RillRun.iterate h hi hs hsched le_rfl hl hz
  rw [Nat.zero_add] at hen hW
  exact ⟨Ribbon.high h.toParameters,h.small_rank hh,Alphabet z',inferInstance,
    lastLength (duration n p) k,activeRows z',P,by omega,h.alphabet hj (hW.card hb hu),
    fun x => (active_rows_en z' x).trans ((WeightToll.forward hb _ _ _).trans
      ((hen x).trans (h.last hj))),h.marks hj hC,
    fun x y hy => active_represents (hrep x y hy).represents⟩

end Plan

end LogRank.RillRun
