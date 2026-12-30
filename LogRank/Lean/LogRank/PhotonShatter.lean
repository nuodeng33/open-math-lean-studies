module

public import LogRank.PhotonAdaptive
public import LogRank.PhotonProtocol

/-! A balanced tree can choose its column after earlier answers. One representative per leaf suffices. -/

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

inductive Branch (f : X → Y → Bool) : Finset X → ℕ → Prop where
  | leaf (i : X) : Branch f {i} 0
  | fork {S T : Finset X} {k : ℕ} (y : Y) (h : S ⊆ T)
    (hlow : ∀ i ∈ S, f i y = false) (hhigh : ∀ i ∈ T \ S, f i y ≠ false)
    (l : Branch f S k) (r : Branch f (T \ S) k) : Branch f T (k+1)

theorem Branch.card (h : Branch f S k) : S.card = 2^k := by
  induction h with
  | leaf i => simp
  | @fork U T k y h _ _ _ _ l r =>
    rw [pow_succ]
    have he := card_sdiff_add_card_eq_card h
    omega

theorem Branch.nonempty (h : Branch f S k) : S.Nonempty :=
  Finset.card_pos.mp (by rw [h.card]; positivity)

variable [Fintype I] [Fintype J] {v : X → I → ℝ} {u : X → J → ℝ} {L : Y → Matrix J I ℝ}

theorem Branch.earn (h : Branch f S k) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (hL : Halo.Reads f v u L a) (ha : 1 ≤ a) :
    Earn (signal v u) S ((k:ℝ) * (1/4/a*log a)) := by
  induction h with
  | leaf i =>
    simp only [Nat.cast_zero, zero_mul]
    exact .stop _ (singleton_nonempty _)
  | @fork S T k y h hl hr l r il ir =>
    have step := Earn.step l.nonempty r.nonempty h il ir
      (show SplitFee (signal v u) S T (Share S T * (1-Share S T) / a * log a) from
        filter_charge v u L ha hv hL.output hL.cost hL.read h l.nonempty r.nonempty y false hl hr)
    have he : Share S T = 1/2 := by
      unfold Share
      rw [l.card,(Branch.fork y h hl hr l r).card, pow_succ]
      push_cast
      have hh : (2:ℝ)^k ≠ 0 := by positivity
      field_simp
    rw [he] at step
    convert step using 1
    push_cast
    ring

theorem Branch.width (h : Branch f S k) (hL : Halo.Reads f v u L a) (ha : 1 ≤ a) :
    (k:ℝ) * log a ≤ 4*a * log (size I J) := by
  obtain ⟨z,M,hM,hz⟩ := pad _ _ _ hL (zero_le_one.trans ha)
  have hb := signal_budget hz hM.output (h.earn hz hM ha)
  rw [Fintype.card_sum,Fintype.card_unit] at hb
  rw [size,Nat.cast_add]
  have ha' : 0 < a := zero_lt_one.trans_le ha
  calc
    _ = 4*a*(k*(1/4/a*log a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end LogRank.Photon
