module

public import LogRank.ErasureThreshold
public import LogRank.ErasureBias

/-! An arbitrary law on Boolean predictors. The same test cube works against the whole law, without dependence on its support size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {E : Matrix X Y ℝ} {α : ℝ}

/-- Only the average score on cubes is required. Each test may use a fresh prediction table. -/
def Respond (f : X → Y → Bool) (E : Matrix X Y ℝ) (d : ℕ) (α : ℝ) :=
  ∀ {n : ℕ} (C : Cube f E n), ∃ g : X → Y → Bool, Small g 0 d ∧
    (2:ℝ)^n*n*α ≤ gain g C.points C.labels

def Mix (f : X → Y → Bool) (E : Matrix X Y ℝ) (d : ℕ) (α : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (g : I → X → Y → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Small (g i) 0 d) ∧
    ∀ x y, E x y = 0 → α ≤ ∑ i, p i * hit (f x y) (g i x y)

theorem Mix.respond (h : Mix f E d α) : Respond f E d α := by
  obtain ⟨I,_,p,g,hp,hu,hv,he⟩ := h
  have hn : Nonempty I := by
    by_contra! hh
    simp at hu
  intro n C
  have ht : (2:ℝ)^n*n*α ≤ ∑ i, p i * gain (g i) C.points C.labels := by
    have h0 := sum_le_sum (s := univ) (fun w _ => sum_le_sum (s := univ)
      fun j _ => he _ _ (C.clear j w))
    simp only [C.reads,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h0
    rw [mul_assoc]
    apply h0.trans_eq
    simp only [gain,score,mul_sum]
    rw [sum_comm (s := univ) (t := univ (α := Fin n → Bool))]
    exact sum_congr rfl fun w _ => sum_comm
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => gain (g i) C.points C.labels) univ_nonempty
  refine ⟨g i,hv i,ht.trans ?_⟩
  have h₁ := sum_le_sum (s := univ) fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)
  rwa [← sum_mul,hu,one_mul] at h₁

theorem Respond.small [Fintype Y] (h : Respond f E d (2/3)) : Small f E (128*d) := by
  intro n C
  by_contra! hn
  obtain ⟨g,hg,hs⟩ := h C
  exact hs.not_gt (two_thirds hg C.points C.labels hn)

theorem Respond.bias [Fintype Y] {x : ℝ}
    (h : Respond f E d (1/2+x)) (hx : 0 < x) (hx' : x ≤ 1/2) (C : Cube f E n) :
    (n:ℝ)*(x^2/6) ≤ d*Real.log (6/x^2) := by
  obtain ⟨g,hg,hs⟩ := h C
  exact bias_bound hg C.points C.labels hx hx' hs

end LogRank.Erasure
