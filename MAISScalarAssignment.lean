module

public import MAISScalarCode

@[expose] public section

/-! Scalar recovery uses an injective normalized signed matching for every
minimizing dictionary, not just the existence of one successful dictionary. -/
open Set
open scoped BigOperators Classical
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {D : Fin d → ℝ} {ε : ℝ}

def Thin (w : Fin m → ℝ) := ∀ σ i j, 0 < sign σ * w i → 0 < sign σ * w j → i = j

def Matched (w : Fin m → ℝ) (D : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∃ f : {i // w i ≠ 0} ↪ Fin d, ∀ i, D (f i) ≠ 0 ∧
    1-ε ≤ w i * D (f i) / (|w i| * |D (f i)|)

theorem sign_unique {σ τ : Bool} {x : ℝ} (h : 0 < sign σ*x) (h' : 0 < sign τ*x) :
    σ = τ := by
  cases σ <;> cases τ <;> simp_all [sign] <;> linarith

theorem sign_ex {x : ℝ} (hx : x ≠ 0) : ∃ σ, 0 < sign σ*x := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨false,by simpa [sign]⟩
  · exact ⟨true,by simpa [sign]⟩

theorem sign_same {x y : ℝ} {σ : Bool} (h : 0 < sign σ*x) (h' : 0 < sign σ*y) :
    0 < x*y := by
  simpa only [mul_mul_mul_comm (sign σ) x (sign σ) y,← pow_two,sign_sq,one_mul]
    using mul_pos h h'

theorem sign_transfer {x y : ℝ} {σ : Bool} (h : 0 < sign σ*x) (h' : 0 < x*y) :
    0 < sign σ*y := by
  by_contra! he
  have ht := mul_nonpos_of_nonneg_of_nonpos h.le he
  rw [mul_mul_mul_comm,← pow_two,sign_sq,one_mul] at ht
  exact h'.not_ge ht

theorem aligned (he : 0 ≤ ε) (ht : Thin w) (hs : signs w ⊆ signs D) : Matched w D ε := by
  have h : ∀ i : {i // w i ≠ 0}, ∃ j, 0 < w i * D j := by
    intro i
    obtain ⟨σ,hσ⟩ := sign_ex i.property
    obtain ⟨j,hj⟩ := hs (show σ ∈ signs w from ⟨i,hσ⟩)
    exact ⟨j,sign_same hσ hj⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    obtain ⟨σ,hσ⟩ := sign_ex i.property
    have hy := sign_transfer hσ (hf i)
    rw [hij] at hy
    exact Subtype.ext (ht σ i j hσ (sign_transfer hy (by rw [mul_comm]; exact hf j)))
  refine ⟨⟨f,hi⟩,?_⟩
  intro i
  change D (f i) ≠ 0 ∧ 1-ε ≤ w i * D (f i) / (|w i| * |D (f i)|)
  exact ⟨right_ne_zero_of_mul (hf i).ne',
    by rw [← abs_mul,abs_of_pos (hf i),div_self (hf i).ne']; linarith⟩

theorem matched_signs (he : ε < 1) (h : Matched w D ε) :
    signs w ⊆ signs D ∧ (Thin D → Thin w) := by
  obtain ⟨f,hf⟩ := h
  have hp (i : {i // w i ≠ 0}) : 0 < w i * D (f i) := by
    have ht := (sub_pos.mpr he).trans_le (hf i).2
    exact pos_of_mul_pos_left (by simpa only [div_eq_mul_inv] using ht)
      (inv_nonneg.mpr (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  constructor
  · rintro σ ⟨i,hi⟩
    let a : {i // w i ≠ 0} := ⟨i,right_ne_zero_of_mul hi.ne'⟩
    exact ⟨f a,sign_transfer hi (hp a)⟩
  · intro ht σ i j hi hj
    let a : {i // w i ≠ 0} := ⟨i,right_ne_zero_of_mul hi.ne'⟩
    let b : {i // w i ≠ 0} := ⟨j,right_ne_zero_of_mul hj.ne'⟩
    exact congrArg Subtype.val (f.injective
      (ht σ (f a) (f b) (sign_transfer hi (hp a)) (sign_transfer hj (hp b))))

theorem signs_card (D : Fin d → ℝ) : Fintype.card (signs D) ≤ d := by
  choose f hf using (fun σ : signs D => show ∃ j, 0 < sign σ.val * D j from σ.property)
  have hin : Function.Injective f := by
    intro σ τ h
    have hh := hf σ
    rw [h] at hh
    exact Subtype.ext (sign_unique hh (hf τ))
  simpa using Fintype.card_le_of_injective f hin

structure Canonical (p : Set Bool) (D : Fin d → ℝ) : Prop where
  ok : legal D
  same : signs D = p
  thin : Thin D
  full : ∀ σ ∈ p, peak D σ = 1

theorem canonical_exists {p : Set Bool} (hp : Fintype.card p ≤ d) :
    ∃ D : Fin d → ℝ, Canonical p D := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card p ≤ Fintype.card (Fin d) by rw [Fintype.card_fin]; exact hp)
  let A := fun i => if h : ∃ σ : p, f σ=i then sign h.choose.val else 0
  have hrow (σ : p) : A (f σ) = sign σ.val := by
    have hx : ∃ τ : p, f τ=f σ := ⟨σ,rfl⟩
    rw [show A (f σ) = _ from dif_pos hx, f.injective hx.choose_spec]
  have ha : legal A := by
    intro i
    unfold A
    split
    · rw [sign_abs]
    · simp
  have he {σ : Bool} {i : Fin d} (h : 0 < sign σ*A i) : ∃ hσ : σ ∈ p, f ⟨σ,hσ⟩ = i := by
    by_cases hx : ∃ τ : p, f τ=i
    · obtain ⟨τ,rfl⟩ := hx
      rw [hrow] at h
      have hu := sign_unique h (show 0 < sign τ.val*sign τ.val by rw [← pow_two,sign_sq]; norm_num)
      subst σ
      exact ⟨τ.property,rfl⟩
    · simp only [A,dif_neg hx,mul_zero,lt_self_iff_false] at h
  have hfull (σ : Bool) (hσ : σ ∈ p) : peak A σ = 1 := by
    apply le_antisymm (peak_le ha _)
    have h := peak_bound A σ (f ⟨σ,hσ⟩)
    rw [hrow] at h
    simpa only [← pow_two,sign_sq] using h
  refine ⟨A,ha,?_,?_,hfull⟩
  · ext σ
    constructor
    · rintro ⟨i,hi⟩
      exact (he hi).choose
    · intro hσ
      exact peak_pos.mp (by rw [hfull σ hσ]; norm_num)
  · intro σ i j hi hj
    exact (he hi).choose_spec.symm.trans (he hj).choose_spec

#print axioms canonical_exists
#print axioms matched_signs

end
end MAIS.AlignmentFrontier.Tied.Recovery
