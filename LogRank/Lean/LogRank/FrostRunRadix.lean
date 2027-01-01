module

public import LogRank.PrecisionRadix
public import LogRank.FrostScale

/-! A second perfect power supplies the smaller base required by rank descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

open Refine Precision
variable {p B L a : ℕ}

structure Dial (p B L : ℕ) : Prop where
  old : Radix p B L
  valid : Frost.Scale 1920 (exponent p) L

theorem Dial.higher (h : Dial p B L) (ha : 1 ≤ a) :
    Frost.Scale 1920 (exponent p) (L^a) := by
  obtain ⟨b,he,hb⟩ := h.valid
  refine ⟨b^a,?_,Frost.raise_base hb (Nat.le_self_pow (by omega) _)⟩
  rw [he,← pow_mul,← pow_mul,Nat.mul_comm]

private def target (p : ℕ) := exponent p*(8*1920)+2*1920*(8*1920)

private theorem depth {q : ℕ} (hq : 1 ≤ q) :
    MatchScale.height 1920 (target (1843200*q)) ≤
      MatchScale.height 1920 (target 1843200)*q := by
  unfold MatchScale.height
  rw [Nat.mul_assoc (MatchScale.length 1920)]
  apply Nat.mul_le_mul_left
  unfold target exponent
  omega

private theorem enough {T : ℕ} (ht : MatchScale.height 1920 (target 1843200) ≤ T) :
    ∃ n, ∀ q s B : ℕ, n ≤ q → Parameters (1843200*q) s B →
      Dial (1843200*q) B (s^(15360*q)) := by
  obtain ⟨n,hn⟩ := Precision.radix
  refine ⟨max n (max 100000000 (2^T)),?_⟩
  intro q s B hq hp
  obtain ⟨hnq,hq'⟩ := max_le_iff.mp hq
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq'
  have hs : q ≤ s := le_trans (by omega : q ≤ 1843200*q)
    (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hp.scale)
  constructor
  · rw [show 1843200*q = 120*(15360*q) by omega] at hp ⊢
    exact hn _ _ _ (by omega) hp
  refine ⟨s^q,?_,by decide,?_,?_⟩
  · rw [← pow_mul]
    congr 1
    omega
  · exact le_trans (by omega : (2*1920+28)*1920+16 ≤ s) (Nat.le_self_pow (by omega) _)
  · have hh := (depth (by omega : 1 ≤ q)).trans (Nat.mul_le_mul_right _ ht)
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (h₂.trans hs) _

theorem radix :
    ∃ n, ∀ q s B : ℕ, n ≤ q → Parameters (1843200*q) s B →
      Dial (1843200*q) B (s^(15360*q)) :=
  enough le_rfl

end LogRank.FrostRun
