module

public import LogRank.MotionPrivate

/-! For a binary action the shift and the input column may both be private to Bob. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

structure Acts (ρ : G → Y → Y) : Prop where
  zero : ∀ y, ρ 0 y = y
  add : ∀ t s y, ρ (t+s) y = ρ t (ρ s y)

def moveBit (g : X → Y → Bool) (ρ : G → Y → Y) (x : X) (v : Y × G) :=
  g x v.1 ^^ g x (ρ v.2 v.1)

omit [Fintype G] in
theorem Acts.base (ha : Acts ρ) (g : X → Y → Bool) : anchored (moveBit g ρ) := by
  intro x q
  simp [moveBit,ha.zero]

omit [Fintype G] in
theorem Acts.shared (ha : Acts ρ) (hc : ∀ t, Computes (Translates.change (ρ t) g) c) :
    Vertical (moveBit g ρ) c := by
  intro t
  have he :
      Translates.change (turn t) (moveBit g ρ) =
        fun x p => Translates.change (ρ t) g x (ρ p.2 p.1) := by
    funext x p
    simp only [Translates.change,turn,moveBit,ha.add]
    exact (show ∀ a b d : Bool, ((a ^^ b) ^^ (a ^^ d)) = (b ^^ d) by decide) _ _ _
  rw [he]
  exact (hc t).pullInputs id (fun p : Y × G => ρ p.2 p.1)

variable [Fintype X] [Fintype Y]

omit [AddCommGroup G] in
theorem move_rank (ρ : G → Y → Y) (hr : (bitMatrix g).rank ≤ r) :
    (bitMatrix (moveBit g ρ)).rank ≤ (r+1)^2+1 := by
  let z := fun x (p : Y × G) => g x p.1
  let T (p : Y × G) := (ρ p.2 p.1,p.2)
  have he : (bitMatrix z).rank ≤ r := (rank_pullInputs g id (Prod.fst : Y × G → Y)).trans hr
  have hs := (Paths.signed_rank z).trans (Nat.succ_le_succ he)
  exact (unsigned_rank (Translates.change T z)).trans (Nat.succ_le_succ
    ((Translates.change_rank T z).trans (Nat.pow_le_pow_left hs 2)))

def privateBits (l c : ℕ) := charge (2*l+2) c

theorem private_action [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ) (hc : ∀ t, Computes (Translates.change (ρ t) g) c)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes (moveBit g ρ) (privateBits (height r) c) := by
  have he : (bitMatrix (moveBit g ρ)).rank ≤ 2^(2*height r+1) := by
    have hl := Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_two_height r)) 2
    rw [← pow_mul,mul_comm (height r)] at hl
    exact (move_rank ρ hr).trans (Nat.succ_le_of_lt (few hl))
  have ht := (ha.shared hc).protocol hG hχ (ha.base g) he
  rw [height,Nat.log_pow (by decide)] at ht
  exact ht

theorem privately [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ) (hc : ∀ t, Computes (Translates.change (ρ t) g) c)
    (hr : (bitMatrix g).rank ≤ r) (y : Z → Y) (a : Z → G) :
    Computes (fun x z => g x (y z) ^^ g x (ρ (a z) (y z))) (privateBits (height r) c) :=
  (private_action hG hχ ha hc hr).pullInputs id (fun z => (y z,a z))

end LogRank.Motion
