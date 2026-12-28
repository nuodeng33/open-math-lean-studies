module

public import LogRank.TagClosed

/-! At the limit every reading has an exact realization by an original probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)

def stable (M : Marks J p k θ) (L : ℝ) (z : X → Z → ℝ) (x : X) :
    Set (ℝ × Joint (Z ⊕ J) d) :=
  {q | DegreeLE q.2.1 k ∧
    (∀ y, Jet.eval y ⬝ᵥ down q.2.1 = Jet.eval y ⬝ᵥ p) ∧
    en (q.2.1 - up J (down q.2.1)) ≤ en (correction M q.1) ∧
    Moment.Contractive (Matrix.of q.2.2) ∧
    ∀ i, central ((Matrix.of q.2.2).col i) ∧
      cleanMoment M L q.1 ((Matrix.of q.2.2).col i) ∈ positive z x}

theorem stable_closed (L : ℝ) (z : X → Z → ℝ) (x : X) : IsClosed (stable M L z x) := by
  let U := ℝ × Joint (Z ⊕ J) d
  have hc : Continuous (fun q : U => q.2.1) := continuous_fst.comp continuous_snd
  have hh : Continuous (fun q : U => q.2.2) := continuous_snd.comp continuous_snd
  have hi (i) : Continuous (fun q : U => (Matrix.of q.2.2).col i) :=
    continuous_pi fun a => (continuous_apply_apply a i).comp hh
  unfold stable
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ((contr_closed _ _).preimage hh) ?_)))
  · simp only [DegreeLE,Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply a).comp hc) continuous_const
  · exact isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.dotProduct (down_cont.comp hc)) continuous_const
  · exact isClosed_le (cont_en (hc.sub (up_cont.comp (down_cont.comp hc))))
      (cont_en ((corr_cont M).comp continuous_fst))
  exact isClosed_iInter fun i => ((sym_closed _ d).preimage (hi i)).inter
    ((positive_closed z x d).preimage
      ((clean_cont M L).comp (continuous_fst.prodMk (hi i))))

theorem stable_limit {z : X → Z → ℝ} {x : X}
    (hp : DegreeLE p k) (hd : k+k ≤ d)
    (ht : ∀ H : Op Z d, Moment.Contractive H → (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (residue L θ p) s) < ε^2*(1+Angle.mass H))
    {v : Key (Z ⊕ J) d → ℝ} {H : Op (Z ⊕ J) d}
    (h : (0,v,fun a i => H a i) ∈ stable M L z x) :
    en (Square.read H (residue L θ v) s) < ε^2*(1+Angle.mass H) := by
  obtain ⟨hv,hall,hc,hH,hcol⟩ := h
  have he : v = up J (down v) := by
    rw [corr_zero,en,en,zero_dotProduct] at hc
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm hc (en_nn _)))
  have hm (i) : (downMat H).col i ∈ positive z x := by
    have hem := (hcol i).2
    rw [clean_zero] at hem
    exact hem
  obtain ⟨G,hG,hEq,hc',hfit⟩ := square_probe (downMat H) (down_contractive hH) hm
  rw [transfer_old (v := v) hv hp hd hall he L θ H (fun i => (hcol i).1),hfit]
  have hmass : Angle.mass G ≤ Angle.mass H := by
    rw [hEq,Square.mass_cols,Square.mass_cols]
    exact sum_le_sum fun i _ => down_en (H.col i)
  exact (ht _ hG hc').trans_le (mul_le_mul_of_nonneg_left
    (add_le_add_right hmass _) (sq_nonneg _))

end LogRank.NilTest
