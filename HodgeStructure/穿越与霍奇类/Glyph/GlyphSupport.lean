import GlyphCover
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

def uses (s : Set I) (t : I → ℤ) := t ≠ 0 ∧ ∀ i ∉ s, t i = 0
def Dep (M : List (I → ℤ)) (s : Set I) := ∃ t, uses s t ∧ balanced M t
def Arises (m : I → ℤ) (s : Set I) (L : ℤ) :=
  ∃ t, uses s t ∧ dot (gap m) t = 0 ∧ cost (slots m) t < L

theorem finiteTable (M : List (I → ℤ)) :
    ∃ J : ℤ, 0 < J ∧ ∀ s, Dep M s → ∃ t, uses s t ∧ balanced M t ∧ size t ≤ J := by
  have h : ∀ s : Set I, ∃ t, Dep M s → uses s t ∧ balanced M t := by
    intro s
    by_cases he : Dep M s
    · obtain ⟨t,ht⟩ := he
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose g hg using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun s => size (g s))
  refine ⟨max 1 C,by omega,?_⟩
  intro s hs
  exact ⟨g s,(hg s hs).1,(hg s hs).2,le_trans (hC ⟨s,rfl⟩) (le_max_right _ _)⟩

theorem budgetTable {R : ℤ} {m : I → ℤ} (hr : Realizes M K R m)
    (s : Set I) {J : ℤ} (hj : J ≤ K) :
    Arises m s ((J+1)*R) ↔ ∃ t, uses s t ∧ balanced M t ∧ size t ≤ J := by
  unfold Arises
  simp only [hr.2.2 J hj]

theorem amplified {A : ℤ} (ha : 1 ≤ A) (hb : 0 ≤ B) (hm : digits M B) :
    ∃ (m : I → ℤ) (C : ℤ), (∀ i, 1 ≤ m i) ∧ 0 < C ∧
      ∀ s : Set I, (Dep M s → Arises m s C) ∧ (Arises m s (A*C) → Dep M s) := by
  obtain ⟨J,hj,h0⟩ := finiteTable M
  let K := A*(J+1)-1
  have he : J ≤ K := by unfold K; nlinarith
  obtain ⟨R,m,hr⟩ := simultaneous (K:=K) (hj.trans_le he) hb hm
  have hc : 0 < (J+1)*R := mul_pos (by omega) hr.2.1.1
  refine ⟨m,(J+1)*R,hr.1,hc,?_⟩
  intro s
  constructor
  · intro hs
    exact (budgetTable hr s he).mpr (h0 s hs)
  · intro hs
    rw [show A*((J+1)*R) = (K+1)*R by unfold K; ring] at hs
    obtain ⟨t,ht,hb,_⟩ := (budgetTable hr s (le_refl K)).mp hs
    exact ⟨t,ht,hb⟩

end
end FiniteHodge
