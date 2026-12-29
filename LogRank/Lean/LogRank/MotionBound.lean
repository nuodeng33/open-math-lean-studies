module

public import LogRank.MotionGather

/-! Polynomial prices for the common list, monotone in the sampling length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

def tests (L c : ℕ) := loss L (c+1)
def steps (L c : ℕ) := 16*L*(tests L c + 2)
def cap (L c : ℕ) := steps L c + tests L c + 3 + L*power (c+1)
def order (p : ℕ) := height (12+p+p)
def lengthBound (p : ℕ) := 2*(12+p+p)
def indexBound (p : ℕ) := 2*(1+p*sampleSize (lengthBound p))
def listBound (p : ℕ) := (2*lengthBound p+p+1)*indexBound p
def expense (p : ℕ) := p+listBound p+2*indexBound p
def terminal (p : ℕ) := 2*p+1
def stagesCost (L c : ℕ) := steps L c * expense (cap L c) + terminal (cap L c)

theorem fees (p : ℕ) : bits p (order p) ≤ indexBound p ∧
    choices p p (order p) ≤ listBound p := by
  have hu : 2^order p ≤ lengthBound p := by
    rw [order,height,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have hs : sampleSize (2^order p) ≤ sampleSize (lengthBound p) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)) _
  have hi : bits p (order p) ≤ indexBound p :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) 1)
  exact ⟨hi,Nat.mul_le_mul (by omega) hi⟩

theorem capacity (p : ℕ) : 4096 * 2^p * 2^p ≤ 2^(2*2^order p) := by
  have hu : 12+p+p ≤ 2*2^order p :=
    (lt_two_height _).le.trans (Nat.le_mul_of_pos_left _ (by decide))
  apply le_trans _ (Nat.pow_le_pow_right (by decide) hu)
  rw [pow_add,pow_add]
  exact le_rfl

theorem cap_room (hb : b ≤ steps L c) :
    b+(tests L c+2)+1 ≤ cap L c ∧ L*power (c+1) ≤ cap L c := by
  unfold cap
  omega

theorem chart_card (hr : h < 2^L) (c : ℕ) :
    Fintype.card (Chart h c) ≤ 2^cap L c := by
  simp only [Chart,Fintype.card_fun,Fintype.card_fin]
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (cap_room (b := steps L c) le_rfl).2)
  rw [pow_mul]
  exact Nat.pow_le_pow_left hr.le _

theorem raise_price [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hw : Bundle W T b) (ht : T.Nonempty)
    {F : G → Matrix (Chart h c) (Chart h c) ℝ} {v : Q × G → Chart h c → ℝ}
    (hh : Detector (Chart h c) f A W S F v) (hu : U ⊆ S) (hs : S ⊆ W)
    (hm : W.card ≤ 2^(tests L c+2) * U.card)
    (hv : ∀ u ∈ U, active f A W F v u)
    (hr : h < 2^L) (hp : 0 < h) (hb : b ≤ steps L c) :
    GainOn W T (indexBound (cap L c)) (cap L c + listBound (cap L c)) := by
  let : Nonempty (Fin h) := ⟨⟨0,hp⟩⟩
  have hs₁ := chart_card hr c
  have ht₁ := (Nat.mul_le_mul_left (4096 * 2^cap L c) hs₁).trans (capacity _)
  have ht₂ := (cap_room hb).1
  obtain ⟨H,V,hV,hi,hc,he⟩ := gather hG hχ hw ht hh hu hs hm hv hs₁
    (by omega : b ≤ cap L c) ht₂ ht₁ (capacity _)
  obtain ⟨hl,hn⟩ := fees (cap L c)
  exact ⟨H,V,hV,le_trans hi (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)),
    hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left hn _))),he⟩

end LogRank.Motion
