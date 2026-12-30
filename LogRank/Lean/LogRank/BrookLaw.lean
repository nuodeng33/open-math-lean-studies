module

public import LogRank.BrookBilinear

/-! The two identities needed of the central letter multiplication, tested on the real basis. -/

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


structure Law (M : Matrix I (I × I) ℝ) : Prop where
  symm : ∀ i j k, M i (j,k) = M i (k,j)
  triple : ∀ w i j k, (∑ u, M w (u,k) * M u (i,j)) = ∑ u, M w (i,u) * M u (j,k)

theorem Law.of_real
    (hc : ∀ x y : I → ℝ, M *ᵥ Moment.tens x y = M *ᵥ Moment.tens y x)
    (ha : ∀ x y z : I → ℝ, M *ᵥ Moment.tens (M *ᵥ Moment.tens x y) z =
      M *ᵥ Moment.tens x (M *ᵥ Moment.tens y z)) : Law M := by
  classical
  let e : I → I → ℝ := fun i => Pi.single i (1:ℝ)
  have ht (i j : I) (u : I) : fuse M (e i) (e j) u = M u (i,j) := by
    simp [fuse,e,Pi.single_apply,mul_ite]
  constructor
  · intro w i j
    have h := congrFun (hc (e i) (e j)) w
    simpa only [← fuse_real,ht] using h
  intro w i j k
  have h := congrFun (ha (e i) (e j) (e k)) w
  simp only [← fuse_real] at h
  change (∑ l, ∑ s, M w (l,s) • (fuse M (e i) (e j) l * e k s)) =
    (∑ l, ∑ s, M w (l,s) • (e i l * fuse M (e j) (e k) s)) at h
  simp only [ht,smul_eq_mul] at h
  simpa [e,Pi.single_apply,mul_ite,ite_mul] using h

theorem Law.comm (h : Law M) (x y : I → R) : fuse M x y = fuse M y x := by
  funext w
  unfold fuse
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.symm,mul_comm]

omit [Algebra ℝ R] in
private theorem reorder (f : I → I → I → R) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem Law.assoc (h : Law M) (x y z : I → R) :
    fuse M (fuse M x y) z = fuse M x (fuse M y z) := by
  funext w
  have left : fuse M (fuse M x y) z w =
      ∑ i, ∑ j, ∑ k, (∑ u, M w (u,k) * M u (i,j)) • (x i * (y j * z k)) := by
    simp only [fuse,sum_mul,smul_sum,sum_smul,smul_mul_assoc,smul_smul,mul_assoc]
    conv_lhs =>
      arg 2; ext u; rw [reorder]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => reorder _
  rw [left]
  simp only [h.triple,fuse,sum_smul,mul_sum,smul_sum,mul_smul_comm,smul_smul]
  exact sum_congr rfl fun i _ => (reorder _).symm

end LogRank.Square.Fast.Brook
