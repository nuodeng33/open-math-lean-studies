import BandSimplex

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {α : Type} [Fintype α]

theorem centRel {u : α → κ → ℝ} (hd : ¬ Indep u) :
    ∃ x : α → ℝ, ∃ k, x k ≠ 0 ∧ ∀ i, ∑ j, x j * dot (u i) (u j) = 0 := by
  unfold Indep at hd
  push Not at hd
  obtain ⟨x,hx,k,hk⟩ := hd
  refine ⟨x,k,hk,?_⟩
  intro i
  rw [← right_distribute]
  simp [dot,hx]

def ClosedFit (p : α → ι → ℝ) (v : α → ι → κ → ℝ) (E : ℝ) : Prop :=
  (∀ a i j, 0 < p a i → 0 < p a j → i ≠ j → 1-E ≤ dot (v a i) (v a j)) ∧
  (∀ a c, a ≠ c → ∀ i j, 0 < p a i → 0 < p c j → |dot (v a i) (v c j)| ≤ E)

theorem critical {p : α → ι → ℝ} {v : α → ι → κ → ℝ} {E : ℝ}
    (he : 0 < E) (hn : (Fintype.card α : ℝ) * E = 1)
    (hp : ∀ a, ∑ i, p a i = 1) (hs : Sufficient p)
    (ha : ClosedFit p v E) (hd : ¬ Indep (centers p v)) :
    (∀ a i, 0 < p a i → v a i = centers p v a) ∧
    (∀ a, square (centers p v a) = 1-E) ∧
    ∃ s : α → ℝ, (∀ i, s i ^ 2 = 1) ∧
      (∀ i j, i ≠ j → dot (centers p v i) (centers p v j) = -E * s i * s j) := by
  classical
  obtain ⟨x,k,hk,hx⟩ := centRel hd
  have hlo (a : α) := meanBound (hp a) (hs a).1 (hs a).2 (ha.1 a)
  have hu (a c : α) (hac : a ≠ c) :
      |dot (centers p v a) (centers p v c)| ≤ E :=
    offDiag (balance (hs a).1 (hs a).2) (balance (hs c).1 (hs c).2)
      (fun i j hi hj => ha.2 a c hac i j (active (hs a).1 i hi) (active (hs c).1 j hj))
  obtain ⟨s,_,hsg,hdiag,hg⟩ := signedGram
    (G:=fun i j => dot (centers p v i) (centers p v j)) he hn hlo hu hx k hk
  exact ⟨fun a => rigid (hp a) (hs a).1 (hs a).2 (ha.1 a) (hdiag a).le, hdiag,s,hsg,hg⟩

end Band
