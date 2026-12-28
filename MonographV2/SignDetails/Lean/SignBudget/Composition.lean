module

public import SignBudget.Model

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

variable {m n : ℕ} {p q : Poly} {S T : Pool} {δ σ ρ : ℝ}

theorem Feasible.mono (hp : Feasible m p) (h : m ≤ n) : Feasible n p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact ih.weaken

/-- Substitute the output of the first program into each line of the
second. All previously computed quantities remain available. -/
theorem Built.substitute (hs : Built m S) (hp : p ∈ S) (ht : Built n T) :
    ∃ U, Built (m+n) U ∧ ∀ z ∈ T, Polynomial.comp z p ∈ U := by
  induction ht with
  | start =>
    refine ⟨S,hs,fun z hz => ?_⟩
    rw [eq_X_add_C_of_degree_le_one (mem_degreeLE.mp hz), add_comp, mul_comp, C_comp, X_comp, C_comp]
    exact S.add_mem (scale _ hp) (hs.const_mem _)
  | @gate k T f g _ hf hg ih =>
    obtain ⟨U,hU,H⟩ := ih
    refine ⟨_,hU.gate (H f hf) (H g hg),?_⟩
    intro z hz
    obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hz
    rw [add_comp, mul_comp, C_comp, mul_comp]
    exact mem_step.mpr ⟨a,_,H r hr,rfl⟩

theorem Feasible.comp (hp : Feasible m p) (hq : Feasible n q) :
    Feasible (m+n) (q.comp p) := by
  obtain ⟨S,hs,hp⟩ := hp
  obtain ⟨T,ht,hq⟩ := hq
  obtain ⟨U,hU,h⟩ := hs.substitute hp ht
  exact ⟨U,hU,h q hq⟩

theorem Moves.comp (hp : Moves p δ σ) (hq : Moves q σ ρ) :
    Moves (q.comp p) δ ρ := by
  intro x hx
  obtain ⟨hp₁,hp₂⟩ := hp x hx
  rw [eval_comp, eval_comp]
  refine ⟨(hq _ hp₁).1, ?_⟩
  simpa only [neg_neg] using (hq _ hp₂).2

theorem Moves.fits (hp : Moves p δ σ) (hσ : σ ≤ 1) : Fits p δ (1-σ) := by
  refine ⟨by linarith, ?_⟩
  intro x hx
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp x hx
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Moves.restrict (hp : Moves p δ σ) {δ' : ℝ} (hd : δ ≤ δ') : Moves p δ' σ :=
  fun x hx => hp x ⟨hd.trans hx.1,hx.2⟩

theorem Fits.after {ε : ℝ} (hq : Fits q σ ε) (hp : Moves p δ σ) :
    Fits (q.comp p) δ ε := by
  refine ⟨hq.1, ?_⟩
  intro x hx
  obtain ⟨hp₁,hp₂⟩ := hp x hx
  rw [eval_comp, eval_comp]
  refine ⟨(hq.2 _ hp₁).1, ?_⟩
  simpa only [neg_neg] using (hq.2 _ hp₂).2

end SignBudget
