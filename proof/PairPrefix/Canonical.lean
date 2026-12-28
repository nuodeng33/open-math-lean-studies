module

public import PairPrefix.Omega
public import PairPrefix.Tilt

/-! PAIR-CHARTS. Canonical four-gate spaces for every actual centered pair. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma equiv_U (h : Tower A 0 H₀) (hf : f ∈ A) (mf : Head 8 f) :
    A = addRow E f := by
  have ha : A = addRow E H₀ := h.eq.trans (by rw [E_zero])
  have hh : f - H₀ ∈ E :=
    high_rep grow_E.cap (ha ▸ hf : f ∈ addRow E H₀)
      (by rw [mf.degree];decide) mf.monic h.monic
  rw [sameRow hh,ha]

lemma lower_difference (f g H L X : ℝ[X]) (c : ℝ) (h : g = L + C c) :
    f*g-(H*L-X) = (f-H)*L + X + C c*f := by
  subst g
  ring

lemma replace_rows (A : Space ℝ) (f g H₀ L₀ : ℝ[X]) (c : ℝ) (p : Base) (ha : A = U p)
    (hf : f ∈ A) (hg : g = L₀ + C c) (hl : L p = L₀) (hh : H p = H₀)
    (hr : (f-H₀)*L₀ + Ω p ∈ A) : addRow A (f*g) = V p := by
  have he : f*g-T p ∈ A := by
    rw [T,hl,hh,lower_difference f g H₀ L₀ (Ω p) c hg]
    exact A.add_mem hr (cMul _ hf)
  rw [sameRow he,ha]
  rfl

lemma same_data (f : ℝ[X]) (d e w x y : ℝ) :
    H (data f d e w x y) = H (data f d e 0 0 0) := by
  simp [H,L,Lp,data]

lemma canonical_fourth (h : Tower A 0 H₀) (hf : f ∈ A) (mf : Head 8 f) (mg : Head 4 g) :
    ∃ p : Base, A = U p ∧ addRow A (f*g) = V p := by
  let d := g.coeff 2
  let e := g.coeff 1
  let q := data f d e 0 0 0
  have hh : f-H q ∈ E := canonical_eight mf _ _ _ _ _
  obtain ⟨hv,hz⟩ := low_fourth hh d e
  obtain ⟨w,x,y,hrow⟩ := omega_solve mf d e hv hz
  let p := data f d e w x y
  have ha : A = U p := (U_eq h hf mf _ _ _ _ _).symm
  have hg : g = quart d e + C (g.coeff 0) := quartic_form mg
  rw [← equiv_U h hf mf] at hrow
  exact ⟨p,ha,replace_rows A f g (H q) (quart d e) (g.coeff 0) p ha hf hg
    rfl (same_data f d e w x y) hrow⟩

theorem via_eq (h : Tower A 0 H₀) (v : Via A 8 4 W) :
    ∃ p : Base, A = U p ∧ W = V p := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := v
  have fm := head_of_tilt mf df (by decide) (by rw [tilt8 h hf mf df,mul_zero])
  have gm := head_of_tilt mg dg (by decide) (tilt4 h hg mg dg)
  exact canonical_fourth h hf fm gm

end
end MultiplicationBudget.PairPrefix
