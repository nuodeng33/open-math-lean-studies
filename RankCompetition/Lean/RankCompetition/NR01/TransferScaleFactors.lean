module

public import RankCompetition.NR01.TransferScaleOriginal
public import RankCompetition.NR01.TransferScaleField

/-! Return to the unscaled slack matrix, keeping the original
width and the supports in both factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r t : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def FieldVersion (t : ℕ) (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) :=
  ∃ A : Fin n → Fin r → ℝ, ∃ B : Fin r → Fin n → ℝ,
    (∀ i l, 0 ≤ A i l ∧ RationalAt t (A i l) ∧ (A i l = 0 ↔ U i l = 0)) ∧
    (∀ l j, 0 ≤ B l j ∧ RationalAt t (B l j) ∧ (B l j = 0 ↔ V l j = 0)) ∧
    ∀ i j, slack n i j = ∑ l, A i l*B l j

lemma Compatible.rescale (h : Compatible U V) (hn : 3 ≤ n) (ht : 0 < t)
    (hf : ∀ x, RationalAt n x → RationalAt t x) (hc : RationalAt t (2*cos (theta n))) :
    FieldVersion t U V := by
  obtain ⟨X,hX,hp,hr,_⟩ := h
  have h₀ := mul_pos (by norm_num : (0:ℝ)<2) (Odd.Gon.cos_pos hn)
  refine ⟨fun i l => (X l).u i / (2*cos (theta n)),fun l j => (X l).v j,
    fun i l => ⟨div_nonneg ((X l).un i) h₀.le,rational_div ht (hf _ ((hr l).1 i)) hc,?_⟩,
    fun l j => ⟨(X l).vn j,hf _ ((hr l).2 j),(hp l).2 j⟩,fun i j => ?_⟩
  · simp [(Odd.Gon.cos_pos hn).ne',(hp l).1 i]
  apply mul_left_cancel₀ h₀.ne'
  rw [← hX i j,mul_sum]
  exact sum_congr rfl fun l _ => by
    rw [Term.val]
    field_simp [(Odd.Gon.cos_pos hn).ne']

theorem Compatible.field (h : Compatible U V) (hn : 3 ≤ n) : FieldVersion (2*n) U V :=
  h.rescale hn (by omega) (fun _ => rational_double) (factor_at_double (by omega))

theorem Compatible.odd (h : Compatible U V) (hn : 3 ≤ n) (ho : Odd n) :
    FieldVersion n U V :=
  h.rescale hn ho.pos (fun _ => id) (factor_at_odd ho)

theorem first_case (hn : 21 ≤ n) (ho : Odd n)
    {U : Fin n → Fin 9 → ℝ} {V : Fin 9 → Fin n → ℝ}
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j)
    (he : ∀ i j, slack n i j = ∑ l, U i l * V l j) :
    FieldVersion n U V ∨ 4 ≤ (unfinished (mask U V)).card :=
  (width_nine hn hu hv he).imp_left (fun h => h.odd (by omega) ho)

end RankCompetition.NR01.Transfer.Scale
