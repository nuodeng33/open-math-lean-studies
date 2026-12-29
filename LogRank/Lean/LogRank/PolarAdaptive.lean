module

public import LogRank.PolarBalance

/-! A logarithmic overhead for arbitrary retention rates sharing only a lower bound on their sum. All ranks are real zero-one ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

variable [Fintype X] [Fintype Y]

theorem Adaptive.rank (h : Adaptive f u c) :
    u * (commMatrix f).rank ≤ (2:ℝ)^c := by
  obtain ⟨U,V,hu,hv,G⟩ := corner (commMatrix f)
  obtain ⟨x,y,_,_,hg,A,B,ha,hb,hm,hn,P,hd,he⟩ := h U V
  rw [hu] at hm
  rw [hv] at hn
  have hc : Computes (fun (i : A) (j : B) => f i.val j.val) c := by
    obtain ⟨Q,hq,hq'⟩ := pull_protocol P (Subtype.val : A → X) (Subtype.val : B → Y)
    exact ⟨Q,funext fun i => funext fun j =>
      (hq' i j).trans (he i i.property j j.property),hq.trans_le hd⟩
  have ht : A.card + B.card ≤ (commMatrix f).rank + 2^c :=
    (G A B ha hb).trans (Nat.add_le_add_left hc.rank_le _)
  have h' : (A.card:ℝ)+B.card ≤ (commMatrix f).rank + (2:ℝ)^c := by exact_mod_cast ht
  linarith only [hm,hn,h',mul_le_mul_of_nonneg_right hg
    (show (0:ℝ) ≤ (commMatrix f).rank by positivity)]

theorem log_bound (h : Adaptive f u c) (hu : 1 ≤ u*2^n) :
    Nat.log 2 (commMatrix f).rank ≤ c+n := by
  have ht : ((commMatrix f).rank:ℝ) ≤ 2^(c+n) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right h.rank (by positivity : (0:ℝ) ≤ 2^n),
      mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (commMatrix f).rank)]
  have hh := Nat.log_mono_right (b := 2) (show (commMatrix f).rank ≤ 2^(c+n) by exact_mod_cast ht)
  rwa [Nat.log_pow (by decide)] at hh

theorem adaptive (h : Adaptive f u c) (hu : 1 ≤ u*2^n) :
    detCommComplexity f ≤ c + 2*Nat.log 2 (commMatrix f).rank + 18*n + 22 ∧
    detCommComplexity f ≤ 3*c + 20*n + 22 := by
  have ht := fifteen (balance (level h hu))
  have hg := log_bound h hu
  omega

end LogRank.Polar
