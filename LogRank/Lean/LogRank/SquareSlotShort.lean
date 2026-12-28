module

public import LogRank.SquareSlotCap

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z X : Type} [Fintype Z] {d s k : ℕ} {f q : Key Z d → ℝ}
    {z : X → Z → ℝ} {x : X} {ε : ℝ}

def sampleCap (d : ℕ) : ℝ := cutFee d * (2*((d:ℝ)+2))

theorem sampleCap_pos (d : ℕ) : 0 < sampleCap d :=
  mul_pos (zero_lt_one.trans_le (cutFee_ge _)) (by positivity)

/-- Even-order tests with an a priori cap on the length of each column list. -/
def ShortColumns (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ k → ∀ m, 1 ≤ m → m ≤ Fintype.card (Key Z d) →
    (m:ℝ)*ε^2 ≤ 2*sampleCap d →
    ∀ H : Matrix (Key Z d) (Fin m) ℝ, Hᵀ*H = 1 →
      (∀ i, H.col i ∈ positive z x) →
      en (read H q (s+s)) ≤ (ε^2/2) * m

theorem ShortColumns.restrict (h : ShortColumns z x q k ε)
    (hs : 1 ≤ s) (hsk : s ≤ k) {U : Op Z d} (hu : Uᵀ*U = 1)
    (S : Finset (Key Z d)) (hS : ∀ i ∈ S, F z x *ᵥ U.col i = U.col i)
    (hm : (S.card:ℝ)*ε^2 ≤ 2*sampleCap d) :
    (∑ y, if confined S y then read U q (s+s) y ^ 2 else 0) ≤ ε^2/2 * S.card := by
  rcases S.eq_empty_or_nonempty with he|he
  · have hn (y : Tape (Key Z d) (s+s)) : ¬confined S y := by
      intro hc
      have hi := hc ⟨0,by omega⟩
      simp [he] at hi
    simp only [hn,ite_false,sum_const_zero]
    positivity
  rw [restrict_read]
  refine h _ hs hsk _ (card_pos.mpr he) (card_le_univ _) hm _ (frame_columns hu _) ?_
  intro i
  rw [← F_range]
  exact ⟨U.col (indices S i),hS _ (indices_mem S i)⟩

theorem ShortColumns.monitored (h : ShortColumns z x q k ε)
    (he : 0 < ε) (hq : en q ≤ 2*((d:ℝ)+2)) (hd : 2*k ≤ d) :
    Monitored z x q k ε := by
  intro s hs hsk H hh hp
  have hi : F z x * H = H := by
    ext i j
    obtain ⟨ha,hb⟩ := (mem_positive z x).mp (hp j)
    exact congrFun (F_fix z x ha hb) i
  obtain ⟨U,u,hu,h₀,h₁,heq,hm,hp'⟩ := rotate hh hi
  have hb : en (read U q (s+s)) ≤ sampleCap d :=
    (read_cost (columns_shorten _ hu) q (by omega)).trans
      (mul_le_mul_of_nonneg_left hq (zero_le_one.trans (cutFee_ge d)))
  rw [weighted_energy heq,← hm]
  rw [en_sum] at hb
  exact layer_capped (by omega : 0 < s+s) (fun y => read U q (s+s) y ^ 2)
    (fun _ => sq_nonneg _) (sampleCap_pos d) he hb h₀ h₁
    (fun S hS => h.restrict hs hsk hu S (fun i hi' => hp' i (hS hi')))

theorem correction_energy (hf : en f ≤ 1) {a : ℝ} (ha : |a| ≤ ε) (he : ε ≤ 1) :
    en (concat f f + a • f) ≤ 2*((d:ℝ)+2) := by
  have hh : en (concat f f) ≤ d+1 := (concat_cost _ _).trans
    (mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_right (en_nn _) hf).trans hf))
  have hw : en (a • f) ≤ 1 := by
    rw [en_factor]
    exact (mul_le_of_le_one_right (sq_nonneg _) hf).trans
      (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha.trans he) 2)
  apply (en_add _ _).trans
  linarith

theorem refit_short (z : X → Z → ℝ) (x : X)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(d+1))^2)
    (a : ℝ) (ha : |a| ≤ ε) (hw : ShortColumns z x (concat f f + a • f) k ε) :
    ∃ g : Key Z (d+d) → ℝ,
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g = Jet.eval (z i-z x) ⬝ᵥ f) ∧
      en g ^ 2 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε :=
  refit_double z x hd hf hz hk hkd he he' R hR hs a ha
    (hw.monitored he (correction_energy hf ha he') hkd)

end LogRank.Square
