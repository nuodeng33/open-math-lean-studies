module

public import StagesB.Top

/-! Translation of the actual thirty-one output coordinates. The degree-eight
coefficient of the fixed component is one, including when the source pivot is zero. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial AffineB
noncomputable section
set_option maxHeartbeats 1500000

variable {R : Type} [CommRing R] (x : Labels R)

lemma monic_short : (p₀ (short x)).coeff 8 = 1 := by
  obtain ⟨a,_,c,_⟩ := top_rows x
  let Y := twelve4 x + scalar (x 5)*oct4 x + u4 x
  have h₀ : Top (p₀ Y) 3 1 := by
    unfold Y
    rw [p₀_add,p₀_add]
    refine (c.low ?_).low ?_
    · simp only [p₀_mul,scalar,p₀_quad,oct4];compute_degree!
    simp only [u4,low4,p₀_quad];compute_degree!
  have hv : (p₀ (v4 x)).natDegree < 5 := by simp only [v4,low4,p₀_quad];compute_degree!
  have hr : (p₀ (r4 x)).natDegree < 8 := by simp only [r4,low4,p₀_quad];compute_degree!
  have hm : (p₀ (scalar (x 10)*oct4 x)).natDegree < 8 := by
    simp only [p₀_mul,scalar,p₀_quad,oct4];compute_degree!
  have he := (((c.mul ((a.mul h₀).low hv)).low hm).low hr).value
  change (p₀ (twelve4 x * (oct4 x * Y + v4 x) + scalar (x 10)*oct4 x + r4 x)).coeff 8 = _
  rw [p₀_add,p₀_add,p₀_mul,p₀_add (oct4 x * Y) (v4 x),p₀_mul (oct4 x) Y,he,one_mul,one_mul]

def value (y : Labels R) (i : ℕ) :=
  if hi : i < 31 then y ⟨i,hi⟩ else if i = 32 then 1 else 0

lemma value_short (d n : ℕ) (hd : d < 4) (hu : 4*n+d < 31 ∨ 4*n+d = 32) :
    value (H x) (4*n+d) = (atIndex d (short x)).coeff n := by
  rw [value]
  split
  · next hi =>
      rw [compressed]
      change (atIndex ((4*n+d)%4) (short x)).coeff ((4*n+d)/4) = _
      rw [show (4*n+d)%4=d by omega,show (4*n+d)/4=n by omega]
  next hi =>
    have h : 4*n+d = 32 := hu.resolve_left hi
    rw [ite_eq_left h,show d = 0 by omega,show n = 8 by omega]
    exact (monic_short x).symm

def moveY (y : Labels R) (s t : R) : Labels R := fun j =>
  let n := j.val / 4
  let A := value y (4*(n+1)+0) * (↑(n+1) : R)
  let B := value y (4*(n+1)+1) * (↑(n+1) : R)
  let D := value y (4*(n+1)+2) * (↑(n+1) : R)
  let E := value y (4*(n+1+1)+0) * (↑(n+1+1) : R) * (↑(n+1) : R)
  match j.val%4 with
  | 0 => y j
  | 1 => y j + s*A
  | 2 => y j + t*A
  | _ => y j + t*B + s*D + s*t*E

theorem translation (s t : R) : H (move x s t) = moveY (H x) s t := by
  funext j
  rw [H_move]
  simp only [moveY]
  have a := value_short x 0 (j.val/4+1) (by decide) (by omega)
  have hm : j.val%4 = 0 ∨ j.val%4 = 1 ∨ j.val%4 = 2 ∨ j.val%4 = 3 := by omega
  rcases hm with e|e|e|e
  · simp only [e,atIndex,shift,p₀_quad]
    rw [compressed,e]
    rfl
  · simp only [e,a,atIndex,shift,p₁_quad,coeff_add,coeff_C_mul,coeff_derivative,
      Nat.cast_add,Nat.cast_one]
    rw [compressed,e]
    rfl
  · simp only [e,a,atIndex,shift,p₂_quad,coeff_add,coeff_C_mul,coeff_derivative,
      Nat.cast_add,Nat.cast_one]
    rw [compressed,e]
    rfl
  have b := value_short x 1 (j.val/4+1) (by decide) (by omega)
  have c := value_short x 2 (j.val/4+1) (by decide) (by omega)
  have d := value_short x 0 (j.val/4+1+1) (by decide) (by omega)
  simp only [e,b,c,d,atIndex,shift,p₃_quad,coeff_add,←map_mul,coeff_C_mul,coeff_derivative,
    Nat.cast_add,Nat.cast_one]
  rw [compressed,e]
  rfl

end
end MultiplicationBudget.StagesB
