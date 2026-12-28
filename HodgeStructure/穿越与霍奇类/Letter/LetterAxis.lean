import LetterUpper

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

omit [Fintype X] in
theorem in_span_minimal (z : X → Z → ℝ) (L : ℝ) (p : Key Z d → ℝ)
    (hp : DegreeLE p k)
    (hs : p ∈ Submodule.span ℝ (Set.range fun i => trimEval k (L⁻¹ • z i))) :
    NilTest.Minimal k z L p := by
  refine ⟨hs,?_⟩
  intro q hq matchq
  have he (u : Key Z d → ℝ)
      (hu : u ∈ Submodule.span ℝ (Set.range fun i => trimEval k (L⁻¹ • z i))) :
      u ⬝ᵥ p = u ⬝ᵥ q := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [trimEval_dot _ hp,trimEval_dot _ hq, matchq]
    | zero => simp
    | add u v _ _ e f => rw [add_dotProduct,add_dotProduct,e,f]
    | smul r u _ e => rw [smul_dotProduct, smul_dotProduct,e]
  have hg : en p = p ⬝ᵥ q := he p hs
  rw [en_sub]
  linarith only [hg]

def points (n : ℕ) (δ : ℝ) : Option (Fin n) → Fin n → ℝ
  | none => 0
  | some i => Pi.single i δ

theorem points_binary (n : ℕ) (h : 0 < δ) : binary (points n δ) δ := by
  intro j
  refine ⟨δ,(abs_of_pos h).symm.le,?_⟩
  rintro (_|i)
  · exact Or.inl rfl
  · simp only [points,Pi.single_apply]
    split <;> simp

def agg (n d k : ℕ) (δ r : ℝ) : Key (Fin n) d → ℝ :=
  ∑ i : Fin n, row d k (r • points n δ (some i))

theorem agg_empty (n d k : ℕ) (δ r : ℝ) :
    agg n d k δ r (Jet.empty _ _) = 0 := by
  simp [agg,row,trimEval,Jet.one,Jet.empty,Jet.eval]

theorem agg_degree (n d k : ℕ) (δ r : ℝ) :
    DegreeLE (agg n d k δ r) k := by
  intro w hw
  have h0 : w ≠ Jet.empty _ _ := by
    intro e
    rw [e] at hw
    exact (Nat.not_lt_zero k) hw
  simp [agg,row,trimEval,Jet.one,h0,hw.not_ge]

theorem agg_span (n d k : ℕ) (δ r : ℝ) :
    agg n d k δ r ∈ Submodule.span ℝ
      (Set.range fun i => trimEval (d := d) k (r • points n δ i)) := by
  let V := Submodule.span ℝ (Set.range fun i => trimEval (d := d) k (r • points n δ i))
  have ho : Jet.one (Fin n) d ∈ V := by
    have he : trimEval k (r • points n δ none) = Jet.one (Fin n) d := by
      rw [points,smul_zero]
      funext w
      rw [trimEval,eval_zero]
      by_cases h : w = Jet.empty _ _
      · subst w; simp [Jet.empty]
      · simp [Jet.one,h]
    exact Submodule.subset_span ⟨none,he⟩
  refine V.sum_mem ?_
  intro i _
  exact V.sub_mem (Submodule.subset_span ⟨some i,rfl⟩) ho

theorem ortho_axis (i j : Fin n) (δ r : ℝ) (hk : k ≤ d) :
    row d k (r • points n δ (some i)) ⬝ᵥ row d k (r • points n δ (some j)) =
        if i = j then powers (r*δ) k else 0 := by
  rw [dot_scaled _ _ _ hk,points,points,dotProduct_single,Pi.single_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true,powers]
    apply sum_congr rfl
    intro l _
    rw [mul_pow,mul_pow,mul_pow]
    ring
  · simp [h,Ne.symm h]

theorem agg_at (i : Fin n) (δ r : ℝ) (hk : k ≤ d) :
    row d k (r • points n δ (some i)) ⬝ᵥ agg n d k δ r = powers (r*δ) k := by
  rw [agg,dotProduct_sum]
  simp_rw [ortho_axis _ _ _ _ hk]
  exact Fintype.sum_ite_eq i (fun _ => _)

theorem agg_en (n : ℕ) (δ r : ℝ) (hk : k ≤ d) :
    en (agg n d k δ r) = n * powers (r*δ) k := by
  conv_lhs => rw [en]; lhs; rw [agg]
  rw [sum_dotProduct]
  simp_rw [agg_at _ _ _ hk]
  simp

end LetterCost
end
