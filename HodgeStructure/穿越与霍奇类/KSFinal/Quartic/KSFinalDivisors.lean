import KSFinalQuarticResult

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford KSClifford.System
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- Real infinitesimal (1,1) condition on a rational alternating tensor. -/
def typeTwo (d : ℚ) (x y : Fin 8 → ℝ) (B : QMat) : Prop :=
  B.transpose = -B ∧ D₂ (periodV ℝ d x y) (base ℝ B) = 0

theorem chi_type (he : vDot ℝ d x y=0) : typeTwo d x y actual.χ := by
  rw [← isometryV] at he
  exact ⟨actual.skew,(fibre ℝ).dChi he⟩

theorem split_two (he : vDot ℝ d x y=0) (D : QMat) (h : typeTwo d x y D) :
    ∃ E : QMat, intertwines ℝ d x y E.transpose ∧
      E.transpose * actual.χ = actual.χ * E ∧ D=actual.χ*E := by
  let z := D*actual.dual
  have hm : z*actual.χ = D := by
    unfold z
    rw [mul_assoc,actual.inverse',mul_one]
  have ht : D = actual.χ * z.transpose := by
    have hh := congrArg Matrix.transpose hm
    rw [Matrix.transpose_mul,h.1,actual.skew,neg_mul,neg_inj] at hh
    exact hh.symm
  refine ⟨z.transpose,?_,by rw [Matrix.transpose_transpose,hm];exact ht,ht⟩
  rw [Matrix.transpose_transpose,intertwines]
  have hy := (chi_type he).2
  have hd := h.2
  rw [← hm,map_mul] at hd
  have hu : (fibre ℝ).χ=base ℝ actual.χ := rfl
  rw [← hu] at hd hy
  rw [(fibre ℝ).dPlane hy] at hd
  have hc := congrArg (· * (fibre ℝ).dual) hd
  rw [mul_assoc,(fibre ℝ).inverse,mul_one,zero_mul] at hc
  exact sub_eq_zero.mp hc

theorem two_add (A B : QMat) (ha : typeTwo d x y A) (hb : typeTwo d x y B) :
    typeTwo d x y (A+B) := by
  refine ⟨by rw [Matrix.transpose_add,ha.1,hb.1,neg_add],?_⟩
  have h1 := ha.2
  have h2 := hb.2
  unfold D₂ at h1 h2 ⊢
  rw [map_add,mul_add,add_mul,add_add_add_comm,h1,h2,add_zero]

def squares (d : ℚ) (x y : Fin 8 → ℝ) :=
  Submodule.span ℚ {ω : Fourth ℚ KSFull.C | ∃ A : QMat, typeTwo d x y A ∧ ω=halfWedge A}

def product (A B : QMat) := halfWedge (A+B) - halfWedge A - halfWedge B

def generatedByTwo (d : ℚ) (x y : Fin 8 → ℝ) :=
  Submodule.span ℚ {ω : Fourth ℚ KSFull.C | ∃ A B : QMat,
    typeTwo d x y A ∧ typeTwo d x y B ∧ ω=product A B}

theorem square_mem {A : QMat} (ha : typeTwo d x y A) :
    halfWedge A ∈ squares d x y :=
  Submodule.subset_span ⟨A,ha,rfl⟩

theorem product_mem {A B : QMat} (ha : typeTwo d x y A) (hb : typeTwo d x y B) :
    product A B ∈ squares d x y :=
  (squares d x y).sub_mem ((squares d x y).sub_mem
    (square_mem (two_add A B ha hb)) (square_mem ha)) (square_mem hb)

theorem products_eq (d : ℚ) (x y : Fin 8 → ℝ) :
    generatedByTwo d x y = squares d x y := by
  apply le_antisymm
  · rw [generatedByTwo,Submodule.span_le]
    rintro _ ⟨A,B,ha,hb,rfl⟩
    exact product_mem ha hb
  rw [squares,Submodule.span_le]
  rintro _ ⟨A,ha,rfl⟩
  have hp : product A A ∈ generatedByTwo d x y := Submodule.subset_span ⟨A,A,ha,ha,rfl⟩
  have he : (2:ℚ)⁻¹ • product A A = halfWedge A := by
    funext i j k l
    simp only [product,halfWedge,Pi.smul_apply,Pi.sub_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rw [← he]
  exact (generatedByTwo d x y).smul_mem _ hp

end Quartic
end
end KSFinal
