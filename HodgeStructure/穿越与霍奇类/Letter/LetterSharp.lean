import LetterFit

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

/-- Every positive tolerance allows a finite number of axes. -/
theorem many_axes {S ε : ℝ} (hs : 0 < S) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ h : ℝ, 0 < h ∧ h ≤ ε ∧ (n:ℝ)*h^2 = S := by
  obtain ⟨n,hn⟩ := exists_nat_gt (S/ε^2)
  have hnp : (0 : ℝ) < n := (div_pos hs (sq_pos_of_pos he)).trans hn
  have hp := div_pos hs hnp
  refine ⟨n,Nat.cast_pos.mp hnp,Real.sqrt (S/n),Real.sqrt_pos.mpr hp,?_,?_⟩
  · rw [Real.sqrt_le_iff]
    exact ⟨he.le,(div_le_iff₀ hnp).mpr (by rw [mul_comm]; exact ((div_lt_iff₀
      (sq_pos_of_pos he)).mp hn).le)⟩
  · rw [Real.sq_sqrt hp.le,mul_div_cancel₀ _ hnp.ne']

def factor (k d : ℕ) (δ L R : ℝ) := powers (L⁻¹ * δ) k / powers (R * δ) (d+d)

/-- A minimum-norm realization that forces equality, for any choice of the scales. -/
theorem witness (hk : 0 < k) (hd : k ≤ d) {δ L R ε : ℝ}
    (hδ : 0 < δ) (hl : 0 < L) (hr : 0 < R) (he : 0 < ε) :
    ∃ (n : ℕ) (h : ℝ) (p : Key (Fin n) d → ℝ),
      0 < n ∧ 0 < h ∧ h ≤ ε ∧
      binary (points n δ) δ ∧ DegreeLE p k ∧ p (Jet.empty _ _) = 0 ∧ en p = 1 ∧
      NilTest.Minimal k (points n δ) L p ∧
      (∀ i, Jet.eval (L⁻¹ • points n δ i) ⬝ᵥ p = signal n h i) ∧
      ∀ g : Key (Fin n) (d+d) → ℝ,
        (∀ i, Jet.eval (R • points n δ i) ⬝ᵥ g = signal n h i) →
        factor k d δ L R ≤ en g := by
  have hi := inv_pos.mpr hl
  have hp := powers_pos (mul_pos hi hδ) hk
  obtain ⟨n,hn,h,hh,hle,heq⟩ := many_axes hp he
  refine ⟨n,h,fit n d k δ L⁻¹ h,hn,hh,hle,points_binary _ hδ,fit_degree _ _ _ _ _ _,
    fit_zero _ _ _ _ _ _,?_,fit_min _ _ _ _ _ _,fit_eval hd hk hδ hi h,?_⟩
  · rw [fit_en n hd hk hδ hi,heq,div_self hp.ne']
  · intro g hg
    have hlower := least (le_refl (d+d)) (by omega) hδ hr h g
      (fun w hw => False.elim (hw.not_ge w.property)) hg
    rw [heq] at hlower
    exact hlower

/-- Fixed scales, no observations. The exponent two on en means the
    fourth power of the coefficient norm, as in the pinned CoversMin. -/
def Price (minimal : Bool) (k d : ℕ) (δ L R ε C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X)
    (p : Key Z d → ℝ) (h : ℝ), z x = 0 → binary z δ →
    0 < h → h ≤ ε → DegreeLE p k → p (Jet.empty _ _) = 0 → en p ≤ 1 →
    (minimal = true → NilTest.Minimal k z L p) →
    (∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ p ∈ ({0,h} : Set ℝ)) →
    ∃ g : Key Z (d+d) → ℝ, (∀ i,
      Jet.eval (R • z i) ⬝ᵥ g = Jet.eval (L⁻¹ • z i) ⬝ᵥ p) ∧ en g^2 ≤ C*ε

/-- Both the arbitrary-input and the minimum-input prices at these fixed
    scales are exactly the square of the ratio of the two geometric sums. -/
theorem sharp (minimal : Bool) (hk : 0 < k) (hd : k ≤ d) {δ L R ε C : ℝ}
    (hδ : 0 < δ) (hl : 1 ≤ L) (hr : 1 ≤ R) (he : 0 < ε) :
    Price minimal k d δ L R ε C ↔ (factor k d δ L R)^2 ≤ C*ε := by
  have hl' := zero_lt_one.trans_le hl
  have hr' := zero_lt_one.trans_le hr
  have hpos : 0 < factor k d δ L R := div_pos
    (powers_pos (mul_pos (inv_pos.mpr hl') hδ) hk)
    (powers_pos (mul_pos hr' hδ) (by omega))
  constructor
  · intro hprice
    obtain ⟨n,h,p,_,hh,hm,hz,hdeg,h0,hen,hmin,heval,hbound⟩ :=
      witness hk hd hδ hl' hr' he
    obtain ⟨g,hg,hc⟩ := hprice (points n δ) none p h rfl hz hh hm hdeg h0 hen.le
      (fun _ => hmin) (by
        intro i
        rw [heval]
        cases i <;> simp [signal])
    have low := hbound g (fun i => (hg i).trans (heval i))
    exact (pow_le_pow_left₀ hpos.le low 2).trans hc
  · intro hval X Z _ _ z x p h _ hz _ _ hdeg h0 hen _ _
    obtain ⟨g,hg,hc⟩ := alphabet_upper hz hδ h0 hen hd hdeg (inv_pos.mpr hl')
       ((inv_le_one_of_one_le₀ hl).trans hr) hk
    exact ⟨g,hg,(pow_le_pow_left₀ (en_nn _) hc 2).trans hval⟩

theorem same_price (hk : 0 < k) (hd : k ≤ d) {δ L R ε C : ℝ}
    (hδ : 0 < δ) (hl : 1 ≤ L) (hr : 1 ≤ R) (he : 0 < ε) :
    Price true k d δ L R ε C ↔ Price false k d δ L R ε C :=
  (sharp _ hk hd hδ hl hr he).trans (sharp _ hk hd hδ hl hr he).symm

end LetterCost
end
