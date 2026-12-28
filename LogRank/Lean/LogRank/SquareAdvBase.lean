module

public import LogRank.SquareAdvMeasure

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z I L : Type} [Fintype Z] [Fintype I] [Fintype L] {d : ℕ}

omit [Fintype L] in
theorem read_probe_smul (H : Matrix (Key Z d) L ℝ) (p : Key Z d → ℝ)
    (s : ℕ) (a : ℝ) :
    read (a • H) p s = a^s • read H p s := by
  induction s generalizing p with
  | zero =>
    ext y
    simp only [pow_zero,one_smul,read_nil]
  | succ s ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read (a • H) p _ (Match.cons i x) = a^(s+1)*read H p _ (Match.cons i x)
    rw [read_step,read_step,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [ih,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,smul_eq_mul,pow_succ]
    ring

theorem measure_probe_smul (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ)
    (s : ℕ) (a : ℝ) :
    measure (a • H) p s = (a^s)^2 * measure H p s := by
  simp only [measure,read_probe_smul,en_factor,mul_sum]

/-- The read chain already vanishes at one slot for a residual orthogonal
to the anchored evaluations. -/
theorem measure_one (z : X → Z → ℝ) (x : X) (H : Matrix (Key Z d) L ℝ)
    (p : Matrix (Key Z d) I ℝ) (hp : E (d := d) z x * p = 0)
    (hpos : ∀ i, H.col i ∈ positive z x) :
    measure H p 1 = 0 := by
  have he : E (d := d) z x * H = H := by
    ext a i
    exact congrFun (E_fix z x ((mem_positive z x).mp (hpos i)).1) a
  have he' : Hᵀ * E (d := d) z x = Hᵀ := by
    simpa only [transpose_mul,E_symm] using congrArg transpose he
  have hq : Hᵀ*p = 0 := by
    rw [← he',Matrix.mul_assoc,hp,Matrix.mul_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [read_first]
  have hz : Hᵀ *ᵥ p.col i = 0 := by
    funext l
    exact congrArg (fun M : Matrix L I ℝ => M l i) hq
  rw [hz]
  exact zero_dotProduct _

theorem measure_single (H : Matrix (Key Z d) L ℝ) (p : Key Z d → ℝ) (s : ℕ) :
    measure H (Matrix.of fun a (_ : Unit) => p a) s = en (read H p s) := by
  rw [measure,Fintype.sum_unique]
  rfl

end LogRank.Square
