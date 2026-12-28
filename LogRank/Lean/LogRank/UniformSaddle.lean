module

public import LogRank.BarycentricFactor

/-! A uniform inequality on ordinary finite probability laws.
One function is fixed before the prior, number of outcomes,
weights, and the coupling of the updates are specified. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {F : Matrix A B ℝ} {w : I → ℝ}

def mix (w : I → ℝ) (P : I → A → ℝ) := fun x => avg w (fun i => P i x)

def pair (F : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :=
  avg p fun x => avg q (F x)

def rewardAt (F : Matrix A B ℝ) (w : I → ℝ) (P : I → A → ℝ) (Q : I → B → ℝ) :=
  |avg w (fun i => pair F (P i) (Q i)) - pair F (mix w P) (mix w Q)|

omit [Fintype A] in
theorem mix_nonneg {P : I → A → ℝ} (hw : Paths.Mass w) (hp : ∀ i x, 0 ≤ P i x) (x : A) :
    0 ≤ mix w P x := sum_nonneg fun i _ => mul_nonneg (hw.1 _) (hp i x)

theorem mass_mix {P : I → A → ℝ} (hw : Paths.Mass w) (hp : ∀ i, Paths.Mass (P i)) :
    Paths.Mass (mix w P) := by
  refine ⟨mix_nonneg hw (fun i => (hp i).1),?_⟩
  unfold mix avg
  rw [sum_comm]
  simp only [← mul_sum,fun i => (hp i).2,mul_one,hw.2]

theorem regroup (a : A → Vec r) (P : I → A → ℝ) (w : I → ℝ) :
    center (mix w P) a = center w (fun i => center (P i) a) := by
  ext j
  unfold center avg mix avg
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem dot_pair {a : A → Vec r} {b : B → Vec r}
    (hf : ∀ x y, dot (a x) (b y) = F x y) (p : A → ℝ) (q : B → ℝ) :
    pair F p q = dot (center p a) (center q b) := by
  rw [dot_center]
  simp only [dot_center_right,hf,pair]

abbrev Potential (A B : Type) := (A → ℝ) → (B → ℝ) → ℝ

structure Controls (F : Matrix A B ℝ) (c : ℝ) (T : Potential A B) : Prop where
  bound : ∀ p q, Paths.Mass p → Paths.Mass q → T p q ∈ Set.Icc 0 c
  pay : ∀ {I : Type} [Fintype I] (w : I → ℝ) (P : I → A → ℝ) (Q : I → B → ℝ),
    Paths.Mass w → (∀ i, Paths.Mass (P i)) → (∀ i, Paths.Mass (Q i)) →
    rewardAt F w P Q ≤ avg w (fun i => T (P i) (mix w Q)) - avg w (fun i => T (mix w P) (Q i))

def compactValue (a : A → Vec r) (b : B → Vec r) : Potential A B :=
  fun p q => U (polar a) (center p a) (center q b)

theorem factor_controls (hf : ∀ x y, |F x y| ≤ 1) {a : A → Vec r} {b : B → Vec r}
    (ha : ∀ x, unit (a x)) (hb : ∀ y, unit (b y)) (he : ∀ x y, dot (a x) (b y) = F x y) :
    Controls F (16*scale r) (compactValue a b) := by
  have hy (y) : b y ∈ polar a := ⟨hb y,fun x => (he x y).symm ▸ hf x y⟩
  refine ⟨fun p q hp hq => range_U (polar_left ha hp) (center_unit hq hb) (polar_right hy hq),
    fun {I} _ w P Q hw hp hq => ?_⟩
  simp only [rewardAt,dot_pair he,regroup,compactValue]
  exact shift_bound hw (fun i => polar_left ha (hp i))
    (fun i => center_unit (hq i) hb) (fun i => polar_right hy (hq i))

end LogRank.Saddle
