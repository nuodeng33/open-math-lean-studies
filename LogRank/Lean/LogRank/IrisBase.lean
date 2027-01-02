module

public import LogRank.MicaWord
public import LogRank.BrookReadPhysical

/-! Linear combinations of letters and the first marked coefficient of a symmetric packet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}

def lin (x : I → R) (v : I → ℝ) : R := ∑ i, v i • x i

def cols (x : I → R) (B : Matrix I J ℝ) (j : J) : R := lin x (B.col j)

theorem lin_deep (hx : Deep P 1 x) (v : I → ℝ) : lin x v ∈ P := by
  apply P.sum_mem
  intro i _
  simpa only [pow_one,tint] using hx.tint_of v i

omit [Fintype J] in
theorem cols_deep (hx : Deep P 1 x) (B : Matrix I J ℝ) :
    Deep P 1 (cols x B) := by
  intro j
  rw [pow_one]
  exact lin_deep hx _

theorem cols_tint [DecidableEq J] (x : I → R) (B : Matrix I J ℝ) (w : J → ℝ) :
    tint w (cols x B) = cols x (B * diagonal w) := by
  funext j
  simp only [tint,cols,lin,col_apply,mul_diagonal,smul_sum,smul_smul,mul_comm (w j)]

omit [Fintype I] in
def packet (r : ℝ) (L : R →ₗ[ℝ] ℝ) (x : I → R) : Mica.Packet I where
  form n := r^(n+1) • tensorRead L x (n+1)
  sym n := by
    intro e w
    simp only [Pi.smul_apply,tensorRead,Function.comp_apply]
    rw [Equiv.prod_comp e (fun i => x (w i))]

omit [Fintype I] in
theorem tensor_cons (L : R →ₗ[ℝ] ℝ) (x : I → R) (i : I) (w : Tape I n) :
    tensorRead L x (n+1) (Match.cons i w) =
      tensorRead (wordShift L (x i)) x n w := by
  simp only [tensorRead,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ,wordShift_apply]

omit [Fintype J] in
theorem tensor_lin (L : R →ₗ[ℝ] ℝ) (x : I → R) (v : I → ℝ)
    (z : J → R) (w : Tape J n) :
    tensorRead (wordShift L (lin x v)) z n w =
      ∑ i, v i * tensorRead (wordShift L (x i)) z n w := by
  simp only [tensorRead,wordShift_apply,lin,sum_mul,smul_mul_assoc,map_sum,
    map_smul,smul_eq_mul]

theorem mark (r : ℝ) (L : R →ₗ[ℝ] ℝ) (x : I → R) (v : I → ℝ) (n : ℕ) :
    Mica.marked v ((packet r L x).form n) =
      r^(n+1) • tensorRead (wordShift L (lin x v)) x n := by
  funext w
  simp only [Mica.marked,packet,Pi.smul_apply,smul_eq_mul,tensor_cons,
    tensor_lin,Finset.mul_sum,mul_left_comm (r^(n+1))]

theorem packet_word {Z : Type} [Fintype Z] (r : ℝ) (f : Coef Z d) :
    packet r (pair₁ f) (letterWord (1 : Op Z d)) = Mica.physicalPacket r f := by
  unfold packet Mica.physicalPacket
  congr 1
  funext n
  rw [tensorRead_letterWord]

end LogRank.Iris
