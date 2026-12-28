module

public import LogRank.MatchSlots

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {g : ℕ} {H : Type} [Fintype H]

def lower (v : H → ℝ) (F : (Fin (g+1) → H) → ℝ) : (Fin g → H) → ℝ :=
  fun x => ∑ a, v a * F (cons a x)

def fraction (J : Finset (Fin (g+1))) : ℝ := (Jᶜ.card : ℝ) / (g + 1 : ℝ)

theorem sum_av {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ℝ)
    (F : ι → κ → ℝ) :
    (∑ a, v a * av (F a)) = av (fun i => ∑ a, v a * F a i) := by
  rw [av_sum]
  simp only [av_smul]

theorem lower_ave {ι : Type} [Fintype ι] (v : H → ℝ)
    (F : ι → (Fin (g+1) → H) → ℝ) (x : Fin g → H) :
    lower v (fun z => av (fun i => F i z)) x = av (fun i => lower v (F i) x) :=
  sum_av v (fun a i => F i (cons a x))

theorem lower_shuffle (J : Finset (Fin (g+1))) (v : H → ℝ)
    (F : (Fin (g+1) → H) → ℝ)
    (hs : ∀ i, lower v (fun x => F (x ∘ Equiv.swap 0 i)) =
      if i ∈ J then 0 else lower v F) (x : Fin g → H) :
    lower v (shuffle F) x = fraction J * shuffle (lower v F) x := by
  unfold lower
  simp_rw [shuffle_pull, cons_zero, tail_cons]
  rw [sum_av]
  trans av (fun i => if i ∈ Jᶜ then shuffle (lower v F) x else 0)
  · apply av_congr
    intro i
    simp only [shuffle]
    rw [sum_av]
    by_cases hi : i ∈ J
    · simp only [mem_compl, hi, not_true, ite_false]
      refine (av_congr fun σ => ?_).trans (av_const _)
      exact congrFun ((hs i).trans (ite_eq_left hi)) (x ∘ σ)
    · simp only [mem_compl, hi, not_false_eq_true, ite_true]
      apply av_congr
      intro σ
      exact congrFun ((hs i).trans (ite_eq_right hi)) (x ∘ σ)
  · rw [av, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.card_fin,
      fraction, Nat.cast_add, Nat.cast_one]
    unfold lower
    ring

/-- A contraction through the first slot of a shuffled product. -/
theorem lower_product (J : Finset (Fin (g+1))) (h0 : 0 ∉ J)
    (v : H → ℝ) (hv : v ⬝ᵥ v = 1)
    (a : Fin (g+1) → H → ℝ)
    (ho : ∀ i ∈ J, v ⬝ᵥ a i = 0) (hp : ∀ i ∉ J, a i = v)
    (x : Fin g → H) :
    lower v (shuffle (fun z => ∏ i, a i (z i))) x =
      fraction J * shuffle (fun z => ∏ i, a i.succ (z i)) x := by
  let F (z : Fin (g+1) → H) := ∏ i, a i (z i)
  have change (π : Perm (Fin (g+1))) (z : Fin g → H) :
      lower v (fun t => F (t ∘ π.symm)) z =
        (v ⬝ᵥ a (π 0)) * ∏ i : Fin g, a (π i.succ) (z i) := by
    rw [lower, dotProduct, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [F]
    rw [← Equiv.prod_comp π (fun i => a i ((cons b z ∘ π.symm) i))]
    simp only [Function.comp_apply, symm_apply_apply, Fin.prod_univ_succ, cons_zero, cons_succ,
      mul_assoc]
  have front : lower v F = fun z => ∏ i, a i.succ (z i) := by
    funext z
    simpa [hp 0 h0, hv] using
      change (Equiv.refl _) z
  rw [← front]
  change lower v (shuffle F) x = _
  apply lower_shuffle
  intro i
  funext z
  have h := change (Equiv.swap 0 i) z
  simp only [Equiv.swap_apply_left, Equiv.symm_swap] at h
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, h, ho i hi, zero_mul]
    rfl
  · have he : ∀ k, a (Equiv.swap 0 i k) = a k := by
      intro k
      by_cases hk : k = 0
      · simp [hk, hp _ hi, hp _ h0]
      by_cases hi' : k = i
      · simp [hi', hp _ hi, hp _ h0]
      rw [Equiv.swap_apply_of_ne_of_ne hk hi']
    rw [ite_eq_right hi, h, hp i hi, hv, one_mul, front]
    simp_rw [he]

end LogRank.Match
