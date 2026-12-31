import HybridBlocks

namespace HybridPolarization

open Matrix

abbrev RealSlots (r : ℕ) := Fin 4 × Fin r

def many (r : ℕ) (a b c e : ℤ) : Matrix (RealSlots r) (RealSlots r) ℤ :=
  blockDiagonal (fun _ => four a b c e)

theorem many_scale (r : ℕ) (a b c e : ℤ) :
    (many r a b c e)ᵀ * many r a b c e = sq a b c e • (1 : Matrix (RealSlots r) (RealSlots r) ℤ) := by
  unfold many
  rw [blockDiagonal_transpose, ← blockDiagonal_mul]
  simp_rw [four_scale]
  exact (blockDiagonal_smul (sq a b c e) (1 : Fin r → Matrix (Fin 4) (Fin 4) ℤ)).trans
    (congrArg (fun m => sq a b c e • m) blockDiagonal_one)

theorem many_det (r : ℕ) (a b c e : ℤ) :
    (many r a b c e).det = sq a b c e ^ (2 * r) := by
  simp [many, det_blockDiagonal, four_det, pow_mul]

theorem integral_parameters (d : ℕ) :
    ∃ a b c e : ℤ, sq a b c e = (d:ℤ) := by
  obtain ⟨a,b,c,e,h⟩ := Nat.sum_four_squares d
  refine ⟨a,b,c,e,?_⟩
  unfold sq
  exact_mod_cast h

theorem both (r d : ℕ) :
   ∃ (Q : Matrix (RealSlots r) (RealSlots r) ℤ)
     (N : Matrix (Fin 2) (Fin 2) GaussianInt),
       Qᵀ * Q = (d:ℤ) • (1 : Matrix (RealSlots r) (RealSlots r) ℤ) ∧
       Nᴴ * N = (d:GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ∧
       Q.det = (d:ℤ)^(2*r) ∧ N.det = d ∧
       (Q.det:GaussianInt) * N.det = (d:GaussianInt)^(2*r+1) := by
  obtain ⟨a,b,c,e,h⟩ := integral_parameters d
  let z : GaussianInt := ⟨a,b⟩
  let t : GaussianInt := ⟨c,e⟩
  have he : z * star z + t * star t = (d:GaussianInt) := by
    exact (cast_sq a b c e).trans (by rw [h, Int.cast_natCast])
  have h2 : (two z t).det = d := (two_det z t).trans he
  have h4 : (many r a b c e).det = (d:ℤ)^(2*r) := by rw [many_det,h]
  refine ⟨many r a b c e,two z t,?_,?_,h4,h2,?_⟩
  · rw [many_scale,h]
  · rw [two_scale,he]
  · rw [h4,h2,Int.cast_pow,Int.cast_natCast,pow_succ]

end HybridPolarization
