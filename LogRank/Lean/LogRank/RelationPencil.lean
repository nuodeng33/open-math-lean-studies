module

public import LogRank.RelationSpace
public import LogRank.KernelBudget

/-! Encode all the specialized equations by one polynomial matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Relations
open ProductGrowth Module Matrix Finset MvPolynomial Ridge

variable {X : Type} [Fintype X] {r : ℕ}

def setting (S : Space X) (x : X) (i : Fin (finrank ℝ S)) : ℝ :=
  ((finBasis ℝ S) i).val x

def coeffBasis (v : Fin r → X → ℝ) (S : Space X) :
    Module.Basis (Fin (finrank ℝ (Kernel v S))) ℝ (Kernel v S) := by
  letI : Module.Free ℝ (Kernel v S) := Module.Free.of_divisionRing ℝ (Kernel v S)
  exact finBasis ℝ (Kernel v S)

/-- There are at most H shared real parameters. A function in S may use
any polynomial of degree at most 2^H in them. The parameters themselves
are arbitrary functions on the finite domain. -/
def Encoded (S : Space X) (H : ℕ) : Prop :=
  ∃ p ≤ H, ∃ z : X → Fin p → ℝ, ∀ w : S, ∃ P : MvPolynomial (Fin p) ℝ,
    P.totalDegree ≤ 2^H ∧ ∀ x, eval (z x) P = w.val x

variable {S : Space X} {H H' : ℕ}

omit [Fintype X] in
theorem Encoded.mono (h : Encoded S H) (he : H ≤ H') : Encoded S H' := by
  obtain ⟨p,hp,z,hz⟩ := h
  refine ⟨p,hp.trans he,z,fun w => ?_⟩
  obtain ⟨P,hd,hh⟩ := hz w
  exact ⟨P,hd.trans (Nat.pow_le_pow_right (by decide) he),hh⟩

theorem Encoded.of_dim (h : dim S ≤ H) : Encoded S H := by
  refine ⟨finrank ℝ S,h,setting S,fun w =>
    ⟨∑ i, C ((finBasis ℝ S).repr w i) * MvPolynomial.X i,?_,?_⟩⟩
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,totalDegree_X,zero_add]
    exact Nat.two_pow_pos H
  intro x
  rw [map_sum]
  simp only [map_mul,MvPolynomial.eval_C,eval_X]
  exact expand _ _ _

def equations (v : Fin r → X → ℝ) (S : Space X) (x : X) :
    Matrix (Fin r) (Fin (finrank ℝ (Kernel v S))) ℝ :=
  Matrix.of fun j l => atPoint v S x ((coeffBasis v S) l) j

theorem rank_equations (v : Fin r → X → ℝ) (S : Space X) (x : X) :
    (equations v S x).rank = finrank ℝ (LinearMap.range (atPoint v S x)) := by
  have he : (equations v S x).col = atPoint v S x ∘ (coeffBasis v S) := rfl
  rw [← finrank_span_range_col,he,Set.range_comp,← Submodule.map_span,
    Module.Basis.span_eq,← LinearMap.range_eq_map]

theorem equations_vanish (v : Fin r → X → ℝ) (S : Space X) (x : X) :
    (equations v S x)ᵀ *ᵥ (fun i => v i x) = 0 := by
  funext l
  rw [mulVec,dotProduct_comm]
  let w := (coeffBasis v S) l
  have h : (∑ i, v i * (w.val i).val) = 0 := w.property
  have hx := congrFun h x
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.zero_apply] at hx
  exact hx

theorem Encoded.pencil (h : Encoded S H) (v : Fin r → X → ℝ) :
    ∃ p ≤ H, ∃ (z : X → Fin p → ℝ)
      (B : Matrix (Fin r) (Fin (finrank ℝ (Kernel v S))) (MvPolynomial (Fin p) ℝ)),
      (∀ i j, (B i j).totalDegree ≤ 2^H) ∧ ∀ x, dictionary B (z x) = equations v S x := by
  obtain ⟨p,hp,z,hz⟩ := h
  choose P hd he using hz
  refine ⟨p,hp,z,Matrix.of fun i j => P (((coeffBasis v S) j).val i),
    fun i j => hd _,fun x => ?_⟩
  ext i j
  exact he _ x

end LogRank.Relations
