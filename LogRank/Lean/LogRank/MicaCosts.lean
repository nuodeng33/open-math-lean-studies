module

public import LogRank.MicaChoice

/-! The selected directions keep both a trace allowance and a single bound on the operator defect. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}
variable {W : X → Matrix I H ℝ} {dir : X → I → ℝ} {p : Packet I}
    {old F G : T → Matrix I I ℝ} {τ : T → ℝ} {N : ℕ} {B₀ : ℝ} {z : Fin n → X}

theorem mass_cap (h : ∀ i, Angle.mass (W i) ≤ b) (hb : 0 ≤ b)
    (hr : (n:ℝ)*a^2 ≤ R) (z : Fin n → X) :
    Angle.mass (slab W z a) ≤ R*b := by
  rw [slab_mass]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (z i)) (sq_nonneg a)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr hb

theorem defect_cap (h : ∀ i, Cost (A * W i) b) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hr : (n:ℝ)*a^2 ≤ R) (z : Fin n → X) :
    Cost (A * slab W z a) (R*b) := by
  suffices hh : Cost (A * slab W z a)ᵀ (R*b) by
    simpa only [transpose_transpose] using hh.transp (mul_nonneg hR hb)
  intro v
  rw [transpose_mul,← mulVec_mulVec,slab_sq]
  have he (i) : en ((W i)ᵀ *ᵥ Aᵀ *ᵥ v) ≤ b * en v := by
    rw [mulVec_mulVec,← transpose_mul]
    exact (h i).transp hb v
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he (z i)) (sq_nonneg a)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hb) (en_nn _)

theorem choose_mass (hε : 0 < ε) (ho : Fixed old) (hd : Detects W dir)
    (ht : ∀ j, 0 < τ j) (hr : 0 ≤ R)
    (hb : 0 < b) (hc : ceiling T d ε p < b) :
    ∃ (n : ℕ) (z : Fin n → X) (a : ℝ) (F : T → Matrix I I ℝ),
      (n:ℝ)*a^2 ≤ R ∧ Fits (slab W z a) τ F ∧ Resolves p dir d ε R b τ old F := by
  obtain ⟨N,a,hN,he,ha⟩ := enough_steps ht hr b
  obtain ⟨m,z,G,hm,hg,hu⟩ := choose_list hε ho hd ht ha hb hc hN
  rw [he] at hu
  exact ⟨m,z,a,G,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le)
    (sq_nonneg _)).trans_eq he,hg,hu⟩

end LogRank.Mica
