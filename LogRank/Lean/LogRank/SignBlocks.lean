module

public import LogRank.DiagonalCharge

/-! Joint sign conjugates. Even an arbitrary real square input
is allowed. The mixing amplitudes are normalized in squared norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {q : Y → ℝ} {A : Matrix X X ℝ}

def twist (f : X → Y → Bool) (q : Y → ℝ) (A : Matrix X X ℝ) : Matrix X (X × Y) ℝ :=
  Matrix.of fun i j => q j.2 * (Paths.signed f i j.2 * A i j.1 * Paths.signed f j.1 j.2)

def plainBlocks (q : Y → ℝ) (A : Matrix X X ℝ) : Matrix X (X × Y) ℝ :=
  Matrix.of fun i j => q j.2 * A i j.1

def keep (f : X → Y → Bool) (q : Y → ℝ) (A : Matrix X X ℝ) : Matrix X (X × Y) ℝ :=
  Matrix.of fun i j => if f i j.2 = f j.1 j.2 then q j.2 * A i j.1 else 0

omit [Fintype X] [Fintype Y] in
theorem keep_compliant : Compliant f (keep f q A) := by
  intro i x y h
  simp only [keep,Matrix.of_apply,h,ite_false]

omit [Fintype X] [Fintype Y] in
theorem keep_formula : keep f q A = ((1:ℝ)/2) • (plainBlocks q A + twist f q A) := by
  ext i j
  cases h : f i j.2 <;> cases h' : f j.1 j.2 <;>
    norm_num [keep,plainBlocks,twist,Paths.signed,h,h'] <;> ring

omit [Fintype X] [Fintype Y] in
theorem sign_square (f : X → Y → Bool) (x : X) (y : Y) :
    Paths.signed f x y ^ 2 = 1 := by
  cases h : f x y <;> norm_num [Paths.signed,h]

theorem plainBlocks_gram (A : Matrix X X ℝ) (h : ∑ y, q y ^ 2 = 1) :
    plainBlocks q A * (plainBlocks q A)ᵀ = A * Aᵀ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← one_mul (A i x * _),← h,Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [plainBlocks,of_apply,transpose_apply]
  ring

theorem nuclear_gram {N : Matrix I Z ℝ} (he : M*Mᵀ = N*Nᵀ) :
    nuclear M = nuclear N := by
  classical
  unfold nuclear
  congr 2
  simp only [he]

def preflip (B : Matrix Z X ℝ) (f : X → Y → Bool) (y : Y) : Matrix Z X ℝ :=
  Matrix.of fun i j => B i j * Paths.signed f j y

omit [Fintype Y] in
theorem preflip_mass (B : Matrix Z X ℝ) (f : X → Y → Bool) (y : Y) :
    mass (preflip B f y) = mass B := by
  simp only [mass_sum,preflip,of_apply,mul_pow,sign_square,mul_one]

omit [Fintype Z] [Fintype Y] in
theorem twist_apply (B : Matrix Z X ℝ) (f : X → Y → Bool) (q : Y → ℝ)
    (x : X) (y : Y) (i : Z) :
    (B*twist f q A) i (x,y) = (preflip B f y * A) i x * (q y * Paths.signed f x y) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [preflip,twist,of_apply]
  ring

theorem twist_mass (B : Matrix Z X ℝ) (f : X → Y → Bool) (q : Y → ℝ) :
    mass (B*twist f q A) = ∑ y, mass (preflip B f y * A) * q y ^ 2 := by
  simp only [mass_sum,Fintype.sum_prod_type,twist_apply,mul_pow,sign_square,
    mul_one,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun y i => ∑ x, ((preflip B f y*A) i x)^2 * q y^2)]
  exact sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem PolarTest.twist (h : PolarTest A) (f : X → Y → Bool) (hq : ∑ y, q y ^ 2 = 1) :
    PolarTest (Angle.twist f q A) := by
  intro Z _ B
  rw [twist_mass]
  calc
    _ ≤ ∑ y, mass B * q y^2 := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right ((h (preflip B f y)).trans_eq (preflip_mass _ _ _))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,hq,mul_one]

end LogRank.Angle
