module

public import LogRank.FastInvComplex
public import LogRank.FastInvSubset

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {N m n : ℕ}
    {F G : (I → ℂ) → ℂ}

def Form (n : ℕ) (F : (I → ℂ) → ℂ) := ∃ U : Tape I n → ℝ, poly U = F

theorem Form.rep (hf : Form n F) : ∃ U : Tape I n → ℝ, Invariant U ∧ poly U = F := by
  obtain ⟨U,rfl⟩ := hf
  exact ⟨_,Match.shuffle_perm U,poly_shuffle _⟩

theorem Form.zero (n : ℕ) : Form n (fun _ : I → ℂ => 0) := by
  refine ⟨0,?_⟩
  funext g
  simp [poly]

theorem Form.add (hf : Form n F) (hg : Form n G) :
    Form n (fun g => F g + G g) := by
  obtain ⟨U,rfl⟩ := hf
  obtain ⟨V,rfl⟩ := hg
  refine ⟨U+V,?_⟩
  funext g
  simp only [poly,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem Form.sub (hf : Form n F) (hg : Form n G) :
    Form n (fun g => F g - G g) := by
  obtain ⟨U,rfl⟩ := hf
  obtain ⟨V,rfl⟩ := hg
  refine ⟨U-V,?_⟩
  funext g
  simp only [poly,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem Form.scale (hf : Form n F) (c : ℝ) :
    Form n (fun g => (c:ℂ) * F g) := by
  obtain ⟨U,rfl⟩ := hf
  refine ⟨c • U,?_⟩
  funext g
  simp only [poly,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem Form.mul (hf : Form m F) (hg : Form n G) :
    Form (m+n) (fun g => F g * G g) := by
  obtain ⟨U,rfl⟩ := hf
  obtain ⟨V,rfl⟩ := hg
  exact ⟨_,funext (poly_prod finSumFinEquiv U V)⟩

theorem Form.sum {X : J → (I → ℂ) → ℂ} (hx : ∀ j, Form n (X j)) :
    Form n (fun g => ∑ j, X j g) := by
  choose U hu using hx
  refine ⟨fun y => ∑ j, U j y,?_⟩
  funext g
  simp only [← hu,poly,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

theorem Form.act {A : Type} {X : J → (I → ℂ) → ℂ} (hx : ∀ j, Form n (X j))
    (M : Matrix A J ℝ) (a : A) : Form n (fun g => applyC M (fun j => X j g) a) :=
  Form.sum (X := fun j g => (M a j:ℂ) * X j g) (fun j => (hx j).scale _)

def putVar (X : I → (I → ℂ) → ℂ) (g : I → ℂ) := ∑ i, g i * X i g

theorem put_rep {X : I → (I → ℂ) → ℂ} (hx : ∀ i, Form n (X i)) :
    ∃ U : Tape I (n+1) → ℝ, poly U = putVar X ∧
      ∀ i, Invariant (fun y => U (Match.cons i y)) ∧
        poly (fun y => U (Match.cons i y)) = X i := by
  choose T hT he using fun i => (hx i).rep
  let U := fun y : Tape I (n+1) => T (y 0) (Match.tail y)
  have hh (i : I) : (fun y => U (Match.cons i y)) = T i := by
    funext y
    simp [U]
  refine ⟨U,?_,fun i => by rw [hh]; exact ⟨hT i,he i⟩⟩
  funext g
  rw [poly_cons]
  simp only [hh,he,putVar]

theorem put_form {X : I → (I → ℂ) → ℂ} (hx : ∀ i, Form n (X i)) :
    Form (n+1) (putVar X) := by
  obtain ⟨U,hu,-⟩ := put_rep hx
  exact ⟨U,hu⟩

theorem put_bound {X : I → (I → ℂ) → ℂ} (hn : n+1 ≤ N) (hx : ∀ i, Form n (X i)) :
    sqMean N (putVar X) ≤ ((n:ℝ)+1)*vsq N X := by
  obtain ⟨U,hu,hh⟩ := put_rep hx
  rw [← hu]
  apply (poly_le hn U).trans
  refine le_of_eq ?_
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,vsq]
  congr 1
  have he : en U = ∑ i, en (fun y => U (Match.cons i y)) := by
    rw [en_sum,Match.sum_cons]
    simp only [en_sum]
  rw [he,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← (hh i).2,poly_pair (by omega) _ (hh i).1]

theorem mono_matrix (A : Matrix I I ℝ) (x : Tape I n) (g : I → ℂ) :
    mono x (applyC A g) = ∑ y, (factor A n x y:ℂ) * mono y g := by
  simp only [mono,applyC,Fintype.prod_sum,factor,of_apply,Complex.ofReal_prod,prod_mul_distrib]

theorem poly_matrix (A : Matrix I I ℝ) (U : Tape I n → ℝ) (g : I → ℂ) :
    poly U (applyC A g) = poly (factor Aᵀ n *ᵥ U) g := by
  simp only [poly,mono_matrix,mulVec,dotProduct,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul,mul_sum,factor,of_apply,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Form.comp (hf : Form n F) (A : Matrix I I ℝ) :
    Form n (fun g => F (applyC A g)) := by
  obtain ⟨U,rfl⟩ := hf
  exact ⟨_,(funext (poly_matrix A U)).symm⟩

theorem Form.contract {A : Matrix I I ℝ} (hf : Form n F) (hn : n ≤ N)
    (ha : Moment.Contractive A) : sqMean N (fun g => F (applyC A g)) ≤ sqMean N F := by
  obtain ⟨U,hu,rfl⟩ := hf.rep
  simp only [poly_matrix]
  rw [poly_pair hn _ hu]
  apply (poly_le hn _).trans
  have hh := factor_short ha.trans n U
  rw [one_mul] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end LogRank.Square.Fast
