module

public import LogRank.SieveDiagonal

/-! At capacity, a perturbed diagonal and a sign choice give a strict obstruction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {n : ℕ} {τ W : ℝ}

theorem at_capacity (hn : 2 ≤ n) (ht : 0 < τ) (hu : (n:ℝ) * τ^2 = 1)
    (hp : 0 < W) (hw : W * τ^2 < n) :
    ¬Single n τ W := by
  intro h
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := perturb hn ht hu hp hw
  have hr : (weights q).rank ≤ n :=
    (weights q).rank_le_card_width.trans_eq (Fintype.card_fin _)
  obtain ⟨J,iJ,R,hR,hc⟩ := h _ _ (weights q) hr ((weights_cost hq).trans hq₁).le
  obtain ⟨b,hb,hcost⟩ := signs R q hq₃ (by positivity) hR
  let S := row fun i => b i * √(q i)
  let Q := leftRow fun i => b i * q i
  have hS : Contractive S := by
    apply row_short
    simp only [mul_pow,hb,one_mul,sq_sqrt (hq _),hq₁,le_refl]
  have hQ : Contractive Q := by
    apply left_short
    simp only [mul_pow,hb,one_mul]
    apply le_trans _ hq₁.le
    apply sum_le_sum
    intro i _
    have hi := (single_le_sum (f := q) (fun i _ => hq i) (mem_univ i)).trans_eq hq₁
    exact (sq (q i)).trans_le (mul_le_of_le_one_left (hq i) hi)
  have hh := hc Unit Unit Q S (fun _ => 1) hQ hS (by simp [dotProduct]) (weights_image hq b)
    (fun w hw => (left_probe _ R w hw).trans_le hcost) (fun _ => 1)
  have he : (weights q * Sᵀ) *ᵥ (fun _ => 1) = fun i => b i * q i := by
    ext i
    simpa [mulVec,dotProduct,S] using weights_mul hq b i
  rw [test,he] at hh
  simp only [dotProduct,Fintype.sum_unique,one_pow,mul_one,← sq,mul_pow,hb,one_mul] at hh
  exact hq₂.not_ge hh

theorem single_capacity_iff (hn : 2 ≤ n) (ht : 0 < τ) (hu : (n:ℝ) * τ^2 = 1)
    (hp : 0 < W) :
    Single n τ W ↔ n ≤ W * τ^2 := by
  constructor
  · exact fun h => le_of_not_gt fun hW => at_capacity hn ht hu hp hW h
  intro hw H I _ _ A ha _
  obtain ⟨R,hR,h⟩ := uniform_test (by omega : 0 < n)
    ((Matrix.finrank_range_mulVecLin A).trans_le ha) ht hp hw
  refine ⟨H,inferInstance,R,hR,?_⟩
  intro L K _ _ Q S b _ _ hb he hq
  refine h L K Q _ b ?_ hb he hq
  rintro _ ⟨x,rfl⟩
  exact ⟨Sᵀ *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩

end LogRank.Sieve
