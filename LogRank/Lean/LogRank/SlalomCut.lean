module

public import LogRank.SlalomFilter

/-! The two filters preserve the matched samples up to the selected tolerances. -/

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

private theorem joint_loss [DecidableEq H] (hS : Contractive S)
    (hG : Contractive (1-G)) {y : H → ℝ} {x : L → ℝ}
    (hy : en y = 1) (hx : en x = 1) :
    en (pair y x - joint S (1-G) P *ᵥ pair y x) ≤
      2 * en (pair y x - S *ᵥ pair y x) + 4 * (en (G *ᵥ y) + en (x-P *ᵥ x)) := by
  rw [joint_apply]
  apply (en_tri _ (S *ᵥ pair y x) _).trans
  rw [← mulVec_sub]
  have hs := hS (pair y x - pair ((1-G) *ᵥ y) (P *ᵥ x))
  have hp := en_tri (pair y x) (pair ((1-G) *ᵥ y) x) (pair ((1-G) *ᵥ y) (P *ᵥ x))
  rw [show pair y x - pair ((1-G) *ᵥ y) x = pair (G *ᵥ y) x by
        rw [sub_mulVec, one_mulVec]
        ext; simp only [pair, Pi.sub_apply]; ring,
    show pair ((1-G) *ᵥ y) x - pair ((1-G) *ᵥ y) (P *ᵥ x) =
        pair ((1-G) *ᵥ y) (x-P *ᵥ x) from funext fun _ => (mul_sub _ _ _).symm,
    en_pair, en_pair, hx, mul_one] at hp
  have hj : en ((1-G) *ᵥ y) ≤ 1 := (hG y).trans_eq hy
  have h₀ := mul_le_of_le_one_left (en_nn (x-P *ᵥ x)) hj
  have h₁ := hs.trans hp
  change en _ ≤ _ at h₁
  linarith only [h₀,h₁]

theorem cut [Nonempty X] (h : Acts v w ε ρ) (hh : Sketch w D e)
    (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (ha : 0 < a) (hd : 0 < D) (hη : 0 < η) :
    ∃ T : Matrix (H × L) (H × L) ℝ, Contractive T ∧ Toll T (D*η/a) ∧
      (∑ i, en (pair (v i) (w i) - T *ᵥ pair (v i) (w i))) ≤
        (Fintype.card X:ℝ) * (2*ε + 4*(ρ/η+(e+a))) := by
  classical
  obtain ⟨S,hS,hp,hi⟩ := h
  obtain ⟨P,hP⟩ := shrink_exists (samples w) (by positivity : 0 < (Fintype.card X:ℝ)*a/D)
  have hm := bank_mean hP ha hd hi
  obtain ⟨G,hG⟩ := shrink_exists (bank S P)ᵀ (by positivity : 0 < D*η/a)
  have hJ : Contractive (1-G) := by
    intro y
    rw [test, sub_mulVec, one_mulVec]
    exact hG.drop _
  have hx : (∑ i, en (w i-P *ᵥ w i)) ≤ (Fintype.card X:ℝ) * (e+a) := by
    apply (hh.restrict hP).trans_eq
    rw [div_mul_cancel₀ _ hd.ne', mul_add]
  refine ⟨joint S (1-G) P, dim_compose hS (adv_contract_kron hJ hP.short),
    joint_toll hG, ?_⟩
  apply (sum_le_sum fun i _ => joint_loss (P := P) hS hJ (hv i) (hw i)).trans
  simp only [sum_add_distrib, ← Finset.mul_sum]
  have hg := bank_drop hG ha hd hη hm
  linarith only [hp,hg,hx]

end LogRank.Slalom
