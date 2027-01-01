module

public import LogRank.SlalomStep

/-! Group the new copies into a single ordered word and pay only intrinsic rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

variable {n : ℕ}

def concatenate (L : Type) (n k : ℕ) : Word (Word L n) k ≃ Word L (n*k) where
  toFun x i := x (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  invFun x i j := x (finProdFinEquiv (j,i))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]

omit [Fintype L] in
theorem mono_join (x : L → ℝ) (n k : ℕ) :
    mono x (n*k) ∘ concatenate L n k = mono (mono x n) k := by
  funext l
  rw [Function.comp_apply, mono, mono]
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin n × Fin k ≃ Fin (n*k))]
  simp only [Fintype.prod_prod_type_right, concatenate, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply, mono]

theorem power_rank (w : X → L → ℝ) (hm : (listRank w : ℝ) ≤ m) (k : ℕ) :
    Sketch (fun i => mono (w i) k) (m^k) 0 := by
  obtain ⟨P,_,_,hp,hr⟩ := rank_project w
  refine ⟨matrixPower P k,?_,?_⟩
  · rw [matrixPower_mass, hp]
    exact pow_le_pow_left₀ (by positivity) hm _
  simp only [matrixPower_apply, hr, sub_self, en, zero_dotProduct, sum_const_zero, mul_zero,
    le_refl]

theorem grow {d' e' : ℝ} (h : Sketch w D e) (hd : D ≤ d') (he : e ≤ e') :
    Sketch w d' e' := by
  obtain ⟨P,hp,hh⟩ := h
  exact ⟨P,hp.trans hd,hh.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

theorem power_step [Nonempty X] (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (h : Acts (fun i => mono (v i) n) (fun i => mono (w i) n) ε ρ)
    (hm : Sketch (fun i => mono (v i) n) m f)
    (hd : Sketch (fun i => mono (w i) n) D e)
    (hD : 0 < D) (ha : 0 < a) (hη : 0 < η) (hδ : 0 < δ) (k : ℕ) :
    Sketch (fun i => mono (w i) (n*k)) (m * (D*η/a)^k / δ)
      (2^k * (f + 2*(2*ε + 4*(ρ/η+(e+a)))) + δ) :=
  (step (fun i => (en_mono _ _).trans (by rw [hv i,one_pow]))
    (fun i => (en_mono _ _).trans (by rw [hw i,one_pow])) h hm hd hD ha hη hδ k).rename
      (concatenate L n k) (fun i => mono_join _ n k)

end LogRank.Slalom
