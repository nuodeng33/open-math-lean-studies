import ThinChargeLef

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]
  {T L : Matrix X X ℂ} {u : X → ℤ} {l d : ℤ}

theorem first {T : Matrix X X ℂ} (nz : T ≠ 0) (u : X → ℤ) :
    ∃ (j : ℤ) (x : Matrix X Unit ℂ), Pure u j x ∧ T*x ≠ 0 ∧
      ∀ k, k < j → ∀ y, Pure u k y → T*y = 0 := by
  classical
  let f := Finset.univ.filter (fun i : X => ∃ k, T k i ≠ 0)
  have hf : f.Nonempty := by
    have ne : ¬∀ k i, T k i = 0 := fun h => nz (Matrix.ext h)
    push Not at ne
    obtain ⟨k,i,hi⟩ := ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image f u hf
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨u i, Matrix.single i () 1, basis_pure u i, ?_, ?_⟩
  · intro e
    have he := congrArg (fun Z : Matrix X Unit ℂ => Z k ()) e
    simp only [mul_single_apply_same, mul_one, Matrix.zero_apply] at he
    exact hk he
  · intro j hj y hy
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_contra h
    have ea := hy a s (right_ne_zero_of_mul h)
    dsimp only at ea
    have hb := hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,left_ne_zero_of_mul h⟩)
    omega

theorem no_negative (hard : Lef u d L) (shift : Moves u u T l) (neg : l < 0)
    (hcom : Commute T L) : T = 0 := by
  by_contra ne
  obtain ⟨j,x,hx,nz,early⟩ := first ne u
  by_cases late : d < j
  · let m := (j-d).toNat
    have hj : d + m = j := by dsimp only [m]; omega
    obtain ⟨y,hy,ey⟩ := hard.surj m x (hj.symm ▸ hx)
    apply nz
    rw [← ey, ← Matrix.mul_assoc, (hcom.pow_right m).eq, Matrix.mul_assoc,
      early (d-m) (by omega) y hy, Matrix.mul_zero]
  · let m := (d-j+1).toNat
    have hj : j + 2*(m:ℤ) = d + (↑(m+1 : ℕ) : ℤ) := by
      dsimp only [m]; omega
    have h1 := pure_move (shift_pow hard m) hx
    rw [hj] at h1
    obtain ⟨y,hy,ey⟩ := hard.surj (m+1) (L^m*x) h1
    apply nz
    apply inject_below hard m (j := j+l) (by omega) _ (pure_move shift hx)
    rw [← Matrix.mul_assoc, ← (hcom.pow_right m).eq, Matrix.mul_assoc, ← ey,
       ← Matrix.mul_assoc, (hcom.pow_right (m+1)).eq, Matrix.mul_assoc,
       early _ (by omega) y hy, Matrix.mul_zero]

end ThinCharge.Packet
