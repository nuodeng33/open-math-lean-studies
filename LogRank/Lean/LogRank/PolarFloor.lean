module

public import LogRank.PolarBasis

/-! Every surplus bounds the ambient rank directly, without knowing the input sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

variable [Fintype X] [Fintype Y]

theorem Frequent.rank (hp : Frequent f x y c) :
    (x+y-1) * (commMatrix f).rank ≤ (2:ℝ)^c := by
  obtain ⟨U,V,hu,hv,h⟩ := corner (commMatrix f)
  obtain ⟨A,B,ha,hb,hm,hn,P,hd,he⟩ := hp U V
  rw [hu] at hm
  rw [hv] at hn
  have hc : Computes (fun (i : A) (j : B) => f i.val j.val) c := by
    obtain ⟨Q,hq,hq'⟩ := pull_protocol P (Subtype.val : A → X) (Subtype.val : B → Y)
    exact ⟨Q,funext fun i => funext fun j =>
      (hq' i j).trans (he i i.property j j.property),hq.trans_le hd⟩
  have ht : A.card + B.card ≤ (commMatrix f).rank + 2^c :=
    (h A B ha hb).trans (Nat.add_le_add_left hc.rank_le _)
  have h' : (A.card:ℝ)+B.card ≤ (commMatrix f).rank + (2:ℝ)^c := by exact_mod_cast ht
  linarith only [hm,hn,h']

theorem seven_bound (hp : Frequent f (7/8) (7/8) c) :
    detCommComplexity f ≤ 3*c+2 := by
  have hr : (commMatrix f).rank < 2^(c+1) := by
    have hh : ((commMatrix f).rank:ℝ) < 2^(c+1) := by
      rw [pow_succ]
      linarith only [hp.rank,show 0 < (2:ℝ)^c by positivity]
    exact_mod_cast hh
  have hh : height (commMatrix f).rank ≤ c+1 := by
    by_cases hm : (commMatrix f).rank = 0
    · simp [hm,height]
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hm hr)
  exact (seven hp).cost_le.trans (by omega)

end LogRank.Polar
