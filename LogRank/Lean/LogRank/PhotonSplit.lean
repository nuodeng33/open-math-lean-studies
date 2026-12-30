module

public import LogRank.PhotonRows
public import LogRank.PhotonTwo

/-! A binary split spends its full weighted entropy, even when the two tests do not commute. -/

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

theorem charge (V : View A) (U : View D) (W : View B)
    (ha : A.PosSemidef) (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hap : q ≤ (A*P).trace) (hdq : q ≤ (D*Q).trace) (hdp : D*P = 0) (haq : A*Q = 0) :
    p*(q * log (1/p)) + (1-p)*(q * log (1/(1-p))) ≤
      p*V.val + (1-p)*U.val - W.val := by
  have hb' : B = (1-p) • D + (1-(1-p)) • A := by
    rw [sub_sub_cancel,add_comm]
    exact hb
  have hc := two V W hd ha₁ hd₁ hb hp hp'.le hq hq' hps hpi hqs hqi hap hdq hdp haq
  have he := two U W ha hd₁ ha₁ hb' (by linarith) (by linarith)
    hq hq' hqs hqi hps hpi hdq hap haq hdp
  have hh : p*(A * logOp W).trace + (1-p)*(D * logOp W).trace = W.val := by
    calc
      _ = ((p • A + (1-p) • D) * logOp W).trace := by
        rw [Matrix.add_mul, trace_add,Matrix.smul_mul,Matrix.smul_mul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
      _ = W.val := by rw [← hb,tangent W]
  linarith only [hh,mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp'.le)]

theorem Tests.charge (h : Tests f z q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hsub : S ⊆ T) (hs : S.Nonempty) (hu : (T \ S).Nonempty)
    (y : Y) (c : Bool) (hl : ∀ i ∈ S, f i y = c) (hr : ∀ i ∈ T \ S, f i y ≠ c) :
    let p := (S.card : ℝ) / T.card
    p*(q * log (1/p)) + (1-p)*(q * log (1/(1-p))) ≤
      p*(view z S).val + (1-p)*(view z (T \ S)).val - (view z T).val := by
  obtain ⟨P,hps,hpi,hpl,hpr⟩ := h.pass y c
  obtain ⟨Q,hqs,hqi,hql,hqr⟩ := h.pass y (!c)
  have ht := hs.mono hsub
  have hlt : (S.card:ℝ) / T.card < 1 := by
    rw [div_lt_one (card_pos ht)]
    have h₁ := card_sdiff_add_card_eq_card hsub
    have h₂ := hu.card_pos
    exact_mod_cast (show S.card < T.card by omega)
  apply Photon.charge _ _ _ (avg_psd z S) (avg_psd z (T \ S))
    (trace_one h.unit hs) (trace_one h.unit hu)
    (split_avg z hsub ht) (div_pos (card_pos hs) (card_pos ht)) hlt hq hq' hps hpi hqs hqi
  · exact test_good hs (fun i hi => hpl i (hl i hi))
  · exact test_good hu (fun i hi => hql i (by
      have he := hr i hi
      cases c <;> cases hf : f i y <;> simp_all only [ne_eq,not_true_eq_false,
        Bool.not_false,Bool.not_true]))
  · exact test_zero hps (fun i hi => hpr i (hr i hi))
  · exact test_zero hqs (fun i hi => hqr i (by rw [hl i hi];cases c <;> decide))

end LogRank.Photon
