module

public import LogRank.SignedCost

/-!
Two colors compete for the same rectangle. The weights on cells
are nonnegative but need not be a product, and the test may be
restricted to weights whose density is bounded relative to uniform.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {h B : ℕ} {C : ℝ}

def area (X Y : Type) [Fintype X] [Fintype Y] := (Fintype.card X:ℝ)*Fintype.card Y

def mass (w : X → Y → ℝ) : ℝ := box w univ univ

theorem mass_const (X Y : Type) [Fintype X] [Fintype Y] (c : ℝ) :
    mass (fun _ : X => fun _ : Y => c) = area X Y * c := by
  simp only [mass,box,area,sum_const,nsmul_eq_mul,card_univ,mul_assoc]

theorem area_pos (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    0 < area X Y := by unfold area; positivity

theorem mass_nonneg {w : X → Y → ℝ} (h : ∀ x y, 0 ≤ w x y) : 0 ≤ mass w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _

theorem mass_mono {u v : X → Y → ℝ} (h : ∀ x y, u x y ≤ v x y) : mass u ≤ mass v :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _

open scoped Classical in
def mask (S : Finset X) (T : Finset Y) (x : X) (y : Y) : ℝ :=
  if x ∈ S ∧ y ∈ T then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem mask_range (S : Finset X) (T : Finset Y) (x : X) (y : Y) :
    mask S T x y = 0 ∨ mask S T x y = 1 := by
  classical
  unfold mask
  split <;> simp

omit [Fintype X] [Fintype Y] in
theorem cost_mask (S : Finset X) (T : Finset Y) : Cost (mask S T) 1 := by
  classical
  let a := bit (S : Set X)
  let b := bit (T : Set Y)
  have he : mask S T = fun x y => a x*b y := by
    funext x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [mask,a,b,bit,hx,hy]
  rw [he]
  refine Cost.separable _ _ (fun _ => (bit_range _ _).1)
    (fun _ => (bit_range _ _).1) (fun x y => ?_) zero_le_one
  simpa only [one_mul] using mul_le_mul (bit_range (S : Set X) x).2
    (bit_range (T : Set Y) y).2 (bit_range _ _).1 zero_le_one

def vote (B : ℕ) (f : X → Y → Bool) (b : Bool) (S : Finset X) (T : Finset Y) (x : X)
    (y : Y) : ℝ :=
  (if f x y = b then (B:ℝ) else -((B:ℝ)+1))*mask S T x y

def Smooth (w : X → Y → ℝ) (C : ℝ) : Prop :=
  ∀ x y, area X Y * w x y ≤ C * mass w

/-- One test. Its payoff has to be positive by a specified amount
when the weights have positive total mass. -/
def Edge (f : X → Y → Bool) (B h : ℕ) (C : ℝ) : Prop :=
  ∀ w : X → Y → ℝ, (∀ x y, 0 ≤ w x y) → Smooth w C →
    ∃ (b : Bool) (S : Finset X) (T : Finset Y),
      mass w ≤ (2:ℝ)^h * mass (w * vote B f b S T)

def payment (B h : ℕ) := 1 + (2:ℝ)^h * (B+1)

theorem payment_pos (B h : ℕ) : 0 < payment B h := by unfold payment; positivity

omit [Fintype X] [Fintype Y] in
theorem step_size (B h : ℕ) (f : X → Y → Bool) (b : Bool) (S : Finset X)
    (T : Finset Y) (x : X) (y : Y) :
    |1-(2:ℝ)^h*vote B f b S T x y| ≤ payment B h := by
  have hp : 0 ≤ (2:ℝ)^h := by positivity
  have hb : 0 ≤ (B:ℝ) := by positivity
  rw [abs_le,vote,payment]
  rcases mask_range S T x y with hx|hx <;> rw [hx] <;> split <;> constructor <;> nlinarith

theorem weighted_gap (w : X → Y → ℝ) (B h : ℕ) (f : X → Y → Bool)
    (b : Bool) (S : Finset X) (T : Finset Y) :
    mass (fun x y => w x y * (1-(2:ℝ)^h * vote B f b S T x y)) =
      mass w - (2:ℝ)^h * mass (w * vote B f b S T) := by
  simp only [mass,box,mul_sub,mul_one,sum_sub_distrib,Pi.mul_apply,mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem Edge.relax (e : Edge f B h C) (hc : 0 < C) {w : X → Y → ℝ}
    {A : ℝ} (ha : 0 ≤ A) (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ A) :
    ∃ b S T, C * mass (fun x y => w x y * (1-(2:ℝ)^h*vote B f b S T x y)) ≤
      area X Y * A := by
  have hn : 0 ≤ area X Y * A := by unfold area; positivity
  by_cases hs : Smooth w C
  · obtain ⟨b,S,T,he⟩ := e w (fun x y => (hw x y).1) hs
    refine ⟨b,S,T,?_⟩
    rw [weighted_gap]
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr he)).trans hn
  unfold Smooth at hs
  push Not at hs
  obtain ⟨x,y,hs⟩ := hs
  refine ⟨false,∅,∅,?_⟩
  have he (x : X) (y : Y) : vote B f false ∅ ∅ x y = 0 := by simp [vote,mask]
  simp only [he,mul_zero,sub_zero,mul_one]
  exact hs.le.trans (mul_le_mul_of_nonneg_left (hw x y).2 (by unfold area; positivity))

end LogRank.Positive
