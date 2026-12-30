module

public import LogRank.BeaconOne
public import LogRank.ParcelColor

/-! The two logarithmic losses are additive in the sparsity of the marks and the cost of their certificates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

open Angle
variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]
  {f : X → Y → Bool} {P : X → Finset Y} {z : X → Z → ℝ}
  {h L E : ℕ}

/-- A degree for the coupling event estimate. -/
def depth (H u E : ℕ) := 2^33 * H^2 * u * (E+1)

def rows (H u E L q : ℕ) := 4*(10*H)*(1+(2+depth H u E*(L+2))+(q+1))+1
def cols (H q : ℕ) := 4*(10*H)*(1+(q+1))

theorem count (hL : H ≤ L) (ha : Fintype.card Z ≤ 2^L) (d : ℕ) :
    4*(Fintype.card Z+2^H+1)^d ≤ 2^(2+d*(L+2)) := by
  rw [pow_add,Nat.mul_comm d,pow_mul]
  apply Nat.mul_le_mul (by decide)
  apply Nat.pow_le_pow_left
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have ht := Nat.one_le_pow L 2 (by decide)
  rw [pow_add]
  omega

theorem degree (hH : 16 ≤ H) (hu : 0 < u) {v : I → ℝ} (hx : en v ≤ E) :
    8 * (2^22 * (H:ℝ) * (((34*H:ℕ):ℝ) * (((5*u:ℕ):ℝ)*1)+1)) *
      (en v+1) ≤ depth H u E := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hy : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have ho : 1 ≤ (H:ℝ)*u := one_le_mul_of_one_le_of_one_le hh hy
  have hl : (((34*H:ℕ):ℝ) * (((5*u:ℕ):ℝ)*1)+1) ≤ 256*(H:ℝ)*u := by
    push_cast
    linarith only [ho]
  have hv : 0 ≤ en v := en_nn _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : (0:ℝ) ≤ 2^22*H)) (by norm_num : (0:ℝ) ≤ 8))
    (add_le_add hx le_rfl) (by positivity) (by positivity)).trans_eq ?_
  unfold depth
  push_cast
  ring

theorem masked (hH : 16 ≤ H) (hr : r+1 ≤ 2^H) (hf : (commMatrix f).rank ≤ r)
    (hL : H ≤ L) (ha : Fintype.card Z ≤ 2^L) (he : ∀ x, en (z x) ≤ E)
    (hu : 0 < u) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (hm : ∀ x y, y ∈ P x → Cheap u f z x y) :
    ∃ (A : Finset X) (B : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^(rows H u E L q)*A.card ∧ Fintype.card Y ≤ 2^(cols H q)*B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, f x y = w := by
  unfold rows cols
  apply Parcel.color hf hp hm
  intro T inst w Q hq hw hc hf'
  have hrep : 1 ≤ 4*repeated (5*u) (4*(u:ℝ))⁻¹ := by
    unfold repeated
    linarith only [rep_cost hu]
  refine one (z := fun i : ↥T => z i.val) hH hr hf'
    (by positivity) hrep hq ?_ ?_
    (fun i => degree hH hu (he i.val)) (count hL ha _)
  · intro x y hy
    exact ⟨hw x y hy,((hc x y hy).cert hu |>.separates zero_le_one).times _⟩
  unfold depth
  have : 0 < H := by omega
  positivity

end LogRank.Beacon
