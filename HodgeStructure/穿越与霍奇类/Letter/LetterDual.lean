import LetterGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

def embed (h : d ≤ n) (w : Key Z d) : Key Z n := ⟨w.val,w.property.trans h⟩

omit [Fintype Z] in
theorem embed_injective (hd : d ≤ n) : Function.Injective (embed (Z := Z) hd) := by
  intro v w e
  exact Subtype.ext (congrArg (fun x : Key Z n => x.val) e)

theorem eval_raised (v : Z → ℝ) (h : d ≤ n) (t : ℝ) (b : ℝ) (hb : b ≠ 0)
    (p : Key Z d → ℝ) (hp : p (Jet.empty _ _) = 0) :
    row n n (b • v) ⬝ᵥ Function.extend (embed h) (damp Z d (b*t⁻¹) *ᵥ p) 0 =
    Jet.eval (t • v) ⬝ᵥ p := by
  rw [row,trim_top,sub_dotProduct, dotProduct_extend_zero (embed_injective h),
      dotProduct_extend_zero (embed_injective h)]
  have ho : (Jet.one Z n) ∘ (embed h) = Jet.one Z d := by
    funext w
    have he : embed h w = Jet.empty _ _ ↔ w = Jet.empty _ _ := by
      change embed h w = embed h (Jet.empty Z d) ↔ _
      exact (embed_injective h).eq_iff
    simp only [Function.comp_apply,Jet.one,he]
  rw [ho,one_dot,damp_empty,hp,sub_zero,dotProduct,dotProduct]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [Function.comp_apply, eval_scaled, damp_apply, eval_scaled]
  change b^w.val.length * Jet.eval v w * (((b*t⁻¹)^w.val.length)⁻¹*p w) = _
  by_cases hzero : t = 0
  · by_cases he : w = Jet.empty _ _
    · simp [he,hp]
    have hpos : w.val.length ≠ 0 := fun q => he (Subtype.ext (List.length_eq_zero_iff.mp q))
    simp [hzero,zero_pow hpos]
  rw [mul_pow,inv_pow]
  field_simp

theorem fit_span (z : X → Z → ℝ) {p : Key Z d → ℝ} (hp : p (Jet.empty _ _) = 0)
    (hd : d ≤ n) (hpdeg : DegreeLE p k)
    (a b : ℝ) (hb : b ≠ 0) :
    ∃ (g : Key Z n → ℝ) (c : X → ℝ),
      (∀ i, Jet.eval (b • z i) ⬝ᵥ g = Jet.eval (a • z i) ⬝ᵥ p) ∧
      g = joinRows z c n n b ∧ en g = joinRows z c d k a ⬝ᵥ p := by
  let A : X → Key Z n → ℝ := fun i => row n n (b • z i)
  let s := Submodule.span ℝ (Set.range A)
  obtain ⟨P⟩ := Angle.frameOfSpace s
  let G := Function.extend (embed hd) (damp Z d (b*a⁻¹) *ᵥ p) 0
  let g := P.op *ᵥ G
  have hg : g ∈ s := P.image.le ⟨G,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := A)).mp hg
  have h₀ : g (Jet.empty Z n) = 0 := by
    rw [← hc, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [A,row,trim_top,Jet.one,eval_empty]
  have hf (i : X) : A i ⬝ᵥ g = Jet.eval (a • z i) ⬝ᵥ p := by
    have ha : A i ∈ s := Submodule.subset_span ⟨_,rfl⟩
    unfold g
    rw [Compression.adjoint,P.trans,P.fix ha]
    exact eval_raised _ hd _ _ hb p hp
  refine ⟨g,c,?_,hc.symm,?_⟩
  · intro i
    have e := hf i
    simpa only [A,row,trim_top,sub_dotProduct,one_dot,h₀,sub_zero] using e
  · rw [en,← hc,sum_dotProduct,joinRows,sum_dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct,smul_dotProduct,hc,hf,row,sub_dotProduct,trimEval_dot _ hpdeg,one_dot,
      hp,sub_zero]

end LetterCost
end
