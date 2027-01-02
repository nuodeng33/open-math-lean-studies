module

public import LogRank.FoldOptic
public import LogRank.ExtendWords
public import LogRank.JetDampEval

/-! The physical polynomial before projecting to the graded moment space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Rounds
open scoped Classical

variable {X Z V : Type} [Fintype Z] [Fintype V] {d n G : ℕ}
    {w : Z → ℕ} {u : V → ℕ} {a : ℕ → ℝ} {c : ℝ} {f : Key Z d → ℝ}

def source (n : ℕ) (w : Z → ℕ) (a : ℕ → ℝ) (c : ℝ) (f : Key Z d → ℝ) :
    Key Z n → ℝ :=
  attenuate (a ∘ w) (prolong (D := n) (damp Z d c *ᵥ f))

omit [Fintype V] in
theorem prolong_inject (n : ℕ) (e : Z ↪ V) (f : Key Z d → ℝ) :
    prolong (D := n) (inject d e *ᵥ f) = inject n e *ᵥ prolong f := by
  funext y
  by_cases hy : y ∈ Set.range (along n e)
  · obtain ⟨b,rfl⟩ := hy
    rw [inject_mulVec]
    by_cases hb : b.val.length ≤ d
    · rw [prolong,dite_eq_left ((along_length e b).trans_le hb),
        prolong,dite_eq_left hb]
      exact inject_mulVec e f ⟨b.val,hb⟩
    rw [prolong_deg n _ _ ((along_length e b).symm ▸ lt_of_not_ge hb),
      prolong_deg n f b (lt_of_not_ge hb)]
  rw [inject_zero _ _ _ hy,prolong]
  split
  · next h =>
    apply inject_zero
    rintro ⟨b,hb⟩
    have hl : b.val.length ≤ n := by
      rw [← along_length e b,hb]
      exact y.property
    exact hy ⟨⟨b.val,hl⟩,Subtype.ext (congrArg (fun z : Key V d => z.val) hb)⟩
  rfl

theorem source_inject (n : ℕ) (e : Z ↪ V) (hw : ∀ i, u (e i) = w i)
    (a : ℕ → ℝ) (c : ℝ) (f : Key Z d → ℝ) :
    source n u a c (inject d e *ᵥ f) = inject n e *ᵥ source n w a c f := by
  have he : ∀ i, (a ∘ u) (e i) = (a ∘ w) i := fun i => congrArg a (hw i)
  rw [source,mulVec_mulVec,← inject_damp,← mulVec_mulVec,prolong_inject,
    attenuate_inject e he]
  rfl

theorem source_en (hd : d ≤ n) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (w : Z → ℕ) (f : Key Z d → ℝ) :
    en (source n w a c f) ≤ en f := by
  have hr : ∀ i, 1 ≤ (a ∘ w) i := fun i => ha (w i)
  exact (attenuate_en hr _).trans ((prolong_en hd _).trans_le (damp_contractive Z d hc f))

theorem source_le (hd : d ≤ n) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (w : Z → ℕ) (hf : en f ≤ 1) : en (source n w a c f) ≤ 1 :=
  (source_en hd ha hc w f).trans hf

theorem source_low (n : ℕ) (a : ℕ → ℝ) (c : ℝ) (hf : Low w G f) :
    Low w G (source n w a c f) := by
  intro b hb
  rw [source,attenuate,prolong]
  split
  · next h =>
    rw [damp_apply,hf ⟨b.val,h⟩ hb,mul_zero,zero_div]
  rw [zero_div]

theorem source_empty (n : ℕ) (w : Z → ℕ) (a : ℕ → ℝ) (c : ℝ) (f : Key Z d → ℝ) :
    source n w a c f (empty Z n) = f (empty Z d) := by
  rw [source,attenuate,eval_empty,div_one,prolong,
    dite_eq_left (show (empty Z n).val.length ≤ d from Nat.zero_le _)]
  exact damp_empty c f

end LogRank.Fold
