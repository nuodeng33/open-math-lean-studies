module

public import LogRank.BrookSeriesJoin

/-! Scalar exponential in the nilpotent coefficient ring. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def shortExp (d : ℕ) (x : R) : R :=
  ∑ n ∈ range (d+1), ((n.factorial:ℝ)⁻¹) • x^n

@[simp] theorem shortExp_zero (d : ℕ) : shortExp d (0:R) = 1 := by
  rw [shortExp,sum_range_succ']
  simp

omit [Algebra ℝ R] in
theorem power_tall {z : R} (h : z ∈ P) (n : ℕ) : z^n ∈ P^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact Ideal.mul_mem_mul ih h

theorem Tangent.exp_of [FiniteDimensional ℝ R] {a : ℝ → R} {u : R}
    (hp : P^(d+1) = ⊥) (h : Tangent a u t) (ha : a t ∈ P) (hu : u ∈ P) :
    Tangent (fun s => shortExp d (a s)) (shortExp d (a t) * u) t := by
  have ht := Ideal.mul_mem_mul (power_tall ha d) hu
  rw [← pow_succ,hp,Ideal.mem_bot] at ht
  have hv (n : ℕ) :
      Tangent (fun s => ((n+1).factorial:ℝ)⁻¹ • a s ^ (n+1))
        ((n.factorial:ℝ)⁻¹ • (a t ^ n * u)) t := by
    have hm := (h.pow (n+1)).scale ((n+1).factorial:ℝ)⁻¹
    have hx : ((n+1).factorial:ℝ)⁻¹ * ((n+1:ℕ):ℝ) = (n.factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    rw [smul_smul,hx,Nat.add_sub_cancel] at hm
    exact hm
  have hh : Tangent (fun s => ∑ n ∈ range d, ((n+1).factorial:ℝ)⁻¹ • a s ^ (n+1))
      (∑ n ∈ range d, (n.factorial:ℝ)⁻¹ • (a t ^ n * u)) t :=
    Tangent.sum fun n _ => hv n
  have he : shortExp d (a t) * u = ∑ n ∈ range d, (n.factorial:ℝ)⁻¹ • (a t ^ n * u) := by
    rw [shortExp,sum_range_succ,add_mul,smul_mul_assoc,ht,smul_zero,add_zero,sum_mul]
    exact sum_congr rfl fun _ _ => smul_mul_assoc _ _ _
  rw [he]
  simp only [shortExp,sum_range_succ',pow_zero]
  simpa only [add_zero] using hh.add (Tangent.const ((Nat.factorial 0:ℝ)⁻¹ • (1:R)))

theorem shortExp_add [FiniteDimensional ℝ R] {a b : R} (hp : P^(d+1) = ⊥)
    (ha : a ∈ P) (hb : b ∈ P) :
    shortExp d (a+b) = shortExp d a * shortExp d b := by
  let L := LinearMap.mul ℝ R b
  let f := fun t : ℝ => shortExp d (a+t • b) - shortExp d a * shortExp d (t • b)
  have h₀ : f 0 = 0 := by simp [f]
  have hf (s : ℝ) : Tangent f (L (f s)) s := by
    have ht : s • b ∈ P := by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hb
    have hu : Tangent (fun t : ℝ => a+t • b) b s := by
      simpa only [zero_add] using (Tangent.const a).add (Tangent.line b (t:=s))
    have hr := (hu.exp_of hp (P.add_mem ha ht) hb).sub
      (((Tangent.line b).exp_of hp ht hb).map (LinearMap.mul ℝ R (shortExp d a)))
    convert hr using 1
    · rfl
    change b * (shortExp d (a+s • b)-shortExp d a*shortExp d (s • b)) = _
    change _ = shortExp d (a+s • b)*b - shortExp d a*(shortExp d (s • b)*b)
    ring
  have hL (x : R) : (L^(d+1)) x = 0 := by
    have hs : ∀ i : ℕ, (L^i) x = b^i*x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_assoc]
        rfl
    have he := power_tall hb (d+1)
    rw [hp,Ideal.mem_bot] at he
    rw [hs,he,zero_mul]
  have he := Tangent.rigid _ h₀ hf hL 1
  simpa only [f,one_smul,sub_eq_zero] using he

end LogRank.Square.Fast.Brook
