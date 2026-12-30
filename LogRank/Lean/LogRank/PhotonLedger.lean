module

public import LogRank.PhotonCount
public import LogRank.PhotonFlex
public import LogRank.PhotonFilter

/-! Each split can use new tests on the surviving rows. The bound holds for every adaptive sequence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I]

def SplitFee (z : Matrix X I ℝ) (S T : Finset X) (c : ℝ) : Prop :=
  let p := (S.card:ℝ)/T.card
  c ≤ p*(view z S).val + (1-p)*(view z (T \ S)).val - (view z T).val

def Share (S T : Finset X) : ℝ := S.card / (T.card : ℝ)

theorem share_pos (hs : S.Nonempty) (h : S ⊆ T) : 0 < Share S T :=
  div_pos (card_pos hs) (card_pos (hs.mono h))

theorem share_lt (hs : S.Nonempty) (h : S ⊆ T) (hu : (T \ S).Nonempty) : Share S T < 1 := by
  apply (div_lt_one (card_pos (hs.mono h))).mpr
  have he := card_sdiff_add_card_eq_card h
  have hp := hu.card_pos
  exact_mod_cast (by omega : S.card < T.card)

def income (p u v : ℝ) := p * (u * log (1/p)) + (1-p)*(v * log (1/(1-p)))

theorem independent (hz : ∀ i, z i ⬝ᵥ z i = 1)
    (hl : S ⊆ T) (hs : S.Nonempty) (hu : (T \ S).Nonempty)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : ∀ i ∈ T \ S, P *ᵥ z i = 0) (haq : ∀ i ∈ S, Q *ᵥ z i = 0) :
    SplitFee z S T (income (Share S T) (avg z S * P).trace (avg z (T \ S) * Q).trace) :=
  flex _ _ _ (avg_psd z S) (avg_psd z (T \ S)) (trace_one hz hs) (trace_one hz hu)
    (split_avg z hl (hs.mono hl)) (share_pos hs hl) (share_lt hs hl hu)
    hps hpi hqs hqi (test_zero hps hdp) (test_zero hqs haq)

inductive Earn (z : Matrix X I ℝ) : Finset X → ℝ → Prop where
  | stop (T : Finset X) (ht : T.Nonempty) : Earn z T 0
  | step {S T : Finset X} {l r c : ℝ}
      (hs : S.Nonempty) (hu : (T \ S).Nonempty) (h : S ⊆ T)
      (hl : Earn z S l) (hr : Earn z (T \ S) r) (hc : SplitFee z S T c) :
      Earn z T (c + Share S T * l + (1-Share S T) * r)

theorem Earn.bound {c : ℝ} (h : Earn z T c) (hz : ∀ i, z i ⬝ᵥ z i = 1) :
    T.Nonempty ∧ c ≤ -(view z T).val := by
  induction h with
  | stop T ht => exact ⟨ht,neg_nonneg.mpr ((view z T).nonpos (trace_one hz ht).le)⟩
  | @step S T l r c hs hu h _ _ hc il ir =>
    refine ⟨hs.mono h, ?_⟩
    change c ≤ Share S T * (view z S).val +
      (1-Share S T) * (view z (T \ S)).val - (view z T).val at hc
    linarith only [hc,mul_le_mul_of_nonneg_left il.2 (share_pos hs h).le,
      mul_le_mul_of_nonneg_left ir.2 (sub_nonneg.mpr (share_lt hs h hu).le)]

theorem Earn.budget {c : ℝ} (h : Earn z T c) (hz : ∀ i, z i ⬝ᵥ z i = 1) :
    c ≤ log (Fintype.card I) :=
  (h.bound hz).2.trans (entropy_cap _ (trace_one hz (h.bound hz).1))

end LogRank.Photon
