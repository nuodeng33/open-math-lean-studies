module

public import LogRank.PeriodPairCover

/-! Uniform cost is required for each public shift. No transcript or choice of rectangles is shared. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}

def Fast (f : X → G → Bool) (c : ℕ) : Prop :=
  ∀ x : G, Computes (Translates.change (x+·) f) c

def Gain (B : Finset G) (e : ℕ) : Prop :=
  ∃ (H : AddSubgroup G) (x : G),
    Fintype.card G ≤ 2^e * (points H).card ∧
    2 * B.card * (points H).card < Fintype.card G * (sectionAt B H x).card

def power (c : ℕ) := 6+c+c

theorem codes_card (c : ℕ) : 64*Fintype.card (Codes c) ≤ 2^power c := by
  simp only [Codes,Fintype.card_prod,Fintype.card_fin,power,pow_add,mul_assoc]
  exact le_rfl

omit [Fintype G] in
theorem directional (hG : Spread.Binary G) (ha : A.Nonempty)
    (hL : 2 * size f A B * 2^c ≤ 2^d) (hn : ¬ Drop f A B d)
    (hf : Fast f c) (hs : S ⊆ B) (a : Fin (size f A B) → A)
    (M : Matrix (Fin (size f A B)) (Fin (size f A B)) ℝ) (x : G) :
    ∃ U : Codes c → Angle.Functions (Fin (size f A B)),
      (∀ i, 8 * finrank ℝ (U i) ≤ size f A B) ∧
      ∀ y ∈ S, ∀ z ∈ B, y+z = x → balanced f A (size f A B) y z →
        ∃ i, dir (M *ᵥ coords f a y) ∈ U i := by
  obtain ⟨U,hu,hm⟩ := projected_spaces ha hn hL (hf x) a M
  refine ⟨U,hu,?_⟩
  intro y hy z hz he hl
  have hxy : x+y = z := by rw [← he,add_comm y z,add_assoc,hG y,add_zero]
  rw [← hxy] at hz hl
  exact hm y (hs hy) hz hl

theorem test_gain [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : A.Nonempty) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hL : 2 * size f A B * 2^c ≤ 2^d) (hno : ¬ Drop f A B d)
    (hnb : ¬ Block f A B 2) (hf : Fast f c)
    (hs : S ⊆ B) (hl : B.card ≤ 2^d * S.card)
    (ht : 4096 * 2^(n+d) * size f A B ^ power c ≤ 2^(2*2^k))
    (a : Fin (size f A B) → A) (M : Matrix (Fin (size f A B)) (Fin (size f A B)) ℝ)
    (hu : ∀ y ∈ S, en (dir (M *ᵥ coords f a y)) = 1)
    (hthin : Thin (power c) S (fun y => dir (M *ᵥ coords f a y))) :
    Gain B (2*(1+n*sampleSize (2^k))) := by
  have hs' : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hb.card_pos.trans_le hl))
  have hd : Fintype.card G ≤ 2^(n+d) * S.card := by
    rw [pow_add,mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ hl)
  exact union_increment hG hχ (positive_size f ha hb) hb hn hs' hd ht hu hthin
    (balanced f A (size f A B)) (fun y hy => many_partners hnb (hs hy))
    (codes_card c) (directional hG ha hL hno hf hs a M)

end LogRank.Periods
