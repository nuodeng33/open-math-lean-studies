module

public import LogRank.RankDesignOptimal
public import LogRank.PositiveRoots

/-! Exact unit vectors for the sign table. A row already has unit norm
in every probability-weighted column metric, so only one extra coordinate
is needed to complete all the columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RankDesign

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y I : Type}

private theorem balance [Fintype Y] [Nonempty Y] [Fintype I]
    {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {k : ℕ}
    (H : BlockMoment.Chart f a B k) :
    ∃ (u : X → I → ℝ) (v : Y → I → ℝ),
      (∀ i, u i ⬝ᵥ u i = 1) ∧ (∀ y, v y ⬝ᵥ v y ≤ Fintype.card I) ∧
      ∀ i y, u i ⬝ᵥ v y = Paths.signed f i y := by
  obtain ⟨p,hp,hm,hd,hv⟩ := optimal H
  obtain ⟨R,hr,he⟩ := Angle.root_exists hm
  have hpair (u v : I → ℝ) :
      (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ (cov B p *ᵥ v) := by
    rw [← he,← mulVec_mulVec,dotProduct_mulVec u,← mulVec_transpose,Angle.sym hr]
  have hinv (v : I → ℝ) : cov B p *ᵥ ((cov B p)⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'),one_mulVec]
  refine ⟨fun i => R *ᵥ a i,fun y => R *ᵥ ((cov B p)⁻¹ *ᵥ B y),?_,?_,?_⟩
  · intro i
    rw [hpair,cov_pair]
    simp only [dotProduct_comm (a i),H.sign i,← sq,Angle.sign_square,mul_one,hp]
  · intro y
    rw [hpair,hinv,dotProduct_comm]
    exact hv y
  intro i y
  rw [hpair,hinv,dotProduct_comm,H.sign]

private def pad (v : I → ℝ) (s : ℝ) : I ⊕ Unit → ℝ := Sum.elim v (fun _ => s)

private theorem pad_dot [Fintype I] (v w : I → ℝ) (s t : ℝ) :
    pad v s ⬝ᵥ pad w t = v ⬝ᵥ w + s*t := by
  simp [pad,dotProduct,Fintype.sum_sum_type]

private def complete (v : I → ℝ) [Fintype I] (c : ℝ) : I ⊕ Unit → ℝ :=
  pad ((Real.sqrt c)⁻¹ • v) (Real.sqrt (1 - (v ⬝ᵥ v)/c))

private theorem complete_unit [Fintype I] (v : I → ℝ) {c : ℝ}
    (hc : 0 < c) (hv : v ⬝ᵥ v ≤ c) : complete v c ⬝ᵥ complete v c = 1 := by
  have h := sub_nonneg.mpr ((div_le_one hc).mpr hv)
  rw [complete,pad_dot,Real.mul_self_sqrt h,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hc.le,
    mul_comm,← div_eq_mul_inv,add_sub_cancel]

theorem chart_tight (f : X → Y → Bool) [Fintype X] [Fintype Y] [Nonempty Y]
    {r : ℕ} (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b y ⬝ᵥ b y = 1) ∧
      ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Real.sqrt (r+1 : ℝ) := by
  obtain ⟨I,_,a,B,hI,H⟩ := BlockMoment.coordinates f hr
  obtain ⟨u,v,hu,hv,hs⟩ := balance H
  have hd : Fintype.card I ≤ r+1 := hI.trans_le ((Paths.signed_rank f).trans
    (Nat.succ_le_succ hr))
  refine ⟨I ⊕ Unit,inferInstance,fun i => pad (u i) 0,fun y => complete (v y) (r+1),
    ?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_unit]
    exact Nat.succ_le_succ hd
  · intro i
    rw [pad_dot,hu,zero_mul,add_zero]
  · intro y
    exact complete_unit _ (by positivity) ((hv y).trans (by exact_mod_cast hd))
  intro i y
  change pad (u i) 0 ⬝ᵥ complete (v y) (r+1 : ℝ) = _
  rw [complete,pad_dot,zero_mul,add_zero,dotProduct_smul,smul_eq_mul,hs,mul_comm,
    div_eq_mul_inv]

theorem chart (f : X → Y → Bool) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {r : ℕ} (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
      Fintype.card I ≤ r+3 ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b y ⬝ᵥ b y = 1) ∧
      ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Real.sqrt (r+1 : ℝ) := by
  obtain ⟨I,_,a,b,hI,h⟩ := chart_tight f hr
  exact ⟨I,inferInstance,a,b,Nat.le_succ_of_le hI,h⟩

end LogRank.RankDesign
