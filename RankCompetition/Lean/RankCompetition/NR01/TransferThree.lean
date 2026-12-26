module

public import RankCompetition.NR01.TransferSmallSide
public import RankCompetition.NR01.TransferTransition
public import RankCompetition.NR01.TransferDense

/-! Distinct normalized lift representatives contain independent
triples, detected by the distance matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

lemma independent_triple {F : Fin n → Fin r → ℝ}
    (g : Fin n → (Fin r → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ i j, g i (F j) = distance n i j) :
    Three F := by
  intro W hw
  have hcard : 3 ≤ Fintype.card W := by rw [Fintype.card_coe];exact hw
  let j := (Fin.castLEEmb hcard).trans (Fintype.equivFin W).symm.toEmbedding
  let k := fun i : Fin 3 => (j i).val
  have hk : Function.Injective k := fun _ _ h => j.injective (Subtype.ext h)
  let x (i : Fin 3) : hull F W := ⟨F (k i),mem_hull (j i).property⟩
  have hx : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hh := congrArg (hull F W).subtype ha
    rw [map_sum,map_zero] at hh
    have he (i : Fin 3) : a 0 * distance n (k i) (k 0) +
        (a 1 * distance n (k i) (k 1) + a 2 * distance n (k i) (k 2)) = 0 := by
      have ht := congrArg (g (k i)) hh
      simp [Fin.sum_univ_succ,x,hg] at ht
      exact ht
    have hs (i l) : distance n (k l) (k i) = distance n (k i) (k l) :=
      congrArg (fun M => M (k i) (k l)) (distance_symmetric n)
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    rw [distance_diag] at h₀
    rw [distance_diag,hs 0 1] at h₁
    rw [distance_diag,hs 0 2,hs 1 2] at h₂
    have h₀₁ := distance_positive _ _ (hk.ne (by decide : (0 : Fin 3) ≠ 1))
    have h₀₂ := distance_positive _ _ (hk.ne (by decide : (0 : Fin 3) ≠ 2))
    have h₁₂ := distance_positive _ _ (hk.ne (by decide : (1 : Fin 3) ≠ 2))
    have h0 : a 0 = 0 := by
      apply mul_left_cancel₀ (show 2 * distance n (k 0) (k 1) * distance n (k 0) (k 2) ≠ 0 by
        positivity)
      rw [mul_zero]
      linear_combination distance n (k 0) (k 2) * h₁ + distance n (k 0) (k 1) * h₂ -
        distance n (k 1) (k 2) * h₀
    have h1 : a 1 = 0 := (mul_eq_zero.mp (show a 1 * distance n (k 1) (k 2) = 0 by
      simpa only [h0,mul_zero,zero_mul,zero_add,add_zero] using h₂)).resolve_right h₁₂.ne'
    have h2 : a 2 = 0 := (mul_eq_zero.mp (show a 2 * distance n (k 1) (k 2) = 0 by
      simpa only [h0,mul_zero,zero_mul,zero_add,add_zero] using h₁)).resolve_right h₁₂.ne'
    intro i
    fin_cases i <;> assumption
  simpa only [dim,Fintype.card_fin] using hx.fintype_card_le_finrank

variable [NeZero n] {p : Pair n r} {e : Fin n → LiftVertices p}

lemma three_visible (hn : 3 ≤ n) (h : Visible p e) : Three (fun j => (e j).val) := by
  let g (i : Fin n) : (Fin r → ℝ) →ₗ[ℝ] ℝ := p.mass -
    cos (ray i) • (Complex.reCLM.toLinearMap.comp p.project) -
    sin (ray i) • (Complex.imCLM.toLinearMap.comp p.project)
  apply independent_triple g
  intro i j
  change p.mass (e j).val - cos (ray i) * (p.project (e j).val).re -
    sin (ray i) * (p.project (e j).val).im = _
  rw [((p.normalized hn _).mp (e j).property.1.1).2,h j,distance,Matrix.of_apply,
    root_re,root_im,cos_sub]
  ring

end RankCompetition.NR01.Transfer.SpanCuts
