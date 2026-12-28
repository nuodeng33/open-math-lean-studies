module

public import StructureCompetition.ProjectionAxis.Tests

/-! Ordered walls with repetitions. Every point is either on a wall or lies in a strict gap. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry ProjectionBands Triangulation Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} {n : ℕ}

theorem locate (v : Fin (n+1) → ℝ) (t : ℝ) (lo : v 0 ≤ t) (hi : t ≤ v (Fin.last n)) :
    (∃ i, v i = t) ∨ ∃ i : Fin n, v i.castSucc < t ∧ t < v i.succ := by
  by_cases eq : ∃ i, v i = t
  · exact .inl eq
  push Not at eq
  let U := Finset.univ.filter (fun i => t < v i)
  have ne : U.Nonempty := ⟨Fin.last n,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hi.lt_of_ne (eq _).symm⟩⟩
  let j := U.min' ne
  have lt : t < v j := (Finset.mem_filter.mp (Finset.min'_mem U ne)).2
  have nz : j ≠ 0 := by intro e;rw [e] at lt;exact lo.not_gt lt
  have jp : j.val ≠ 0 := fun e => nz (Fin.ext e)
  let i : Fin n := ⟨j.val-1,by omega⟩
  have e : i.succ = j := by ext; simp only [i,Fin.val_succ];omega
  refine .inr ⟨i,?_,by rwa [e]⟩
  apply lt_of_le_of_ne _ (eq _)
  by_contra! gt
  have le : j ≤ i.castSucc := Finset.min'_le U _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)
  rw [←e] at le
  exact (Fin.castSucc_lt_succ.not_ge le)

theorem between_no_wall {v : Fin (n+1) → ℝ} (mono : Monotone v)
    {t : ℝ} {j : Fin n} (lo : v j.castSucc < t) (hi : t < v j.succ) (i : Fin (n+1)) :
    v i ≠ t := by
  rcases le_or_gt i j.castSucc with h|h
  · exact ((mono h).trans_lt lo).ne
  exact (hi.trans_le (mono (show j.succ ≤ i from Nat.succ_le_of_lt (show j.val < i.val from h)))).ne'

theorem same_sign_inside {f : ℝ → ℝ} (c : Continuous f) {a b : ℝ}
    (h : ∀ t, a < t → t < b → f t ≠ 0) {t u : ℝ}
    (l : a < t) (r : t < b) (l' : a < u) (r' : u < b) : SameSign (f t) (f u) := by
  have no : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f x < 0 → 0 < f y → False := by
    intro x hx y hy neg pos
    obtain ⟨z,hz,e⟩ := isPreconnected_Ioo.intermediate_value hx hy c.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f x) (f y) from ⟨neg.le,pos.le⟩)
    exact h z hz.1 hz.2 e
  rcases (h t l r).lt_or_gt with ht|ht
  · exact SameSign.strict_neg ht ((h u l' r').lt_or_gt.resolve_right
      (no _ ⟨l,r⟩ _ ⟨l',r'⟩ ht))
  exact SameSign.strict_pos ht ((h u l' r').lt_or_gt.resolve_left
    (fun neg => no _ ⟨l',r'⟩ _ ⟨l,r⟩ neg ht))

def OnGaps (A : I → Set (E × ℝ)) (w : Fin (n+1) → Slice E) :=
  ∀ (x : E) (j : Fin n) (t : ℝ), (w j.castSucc).val x < t → t < (w j.succ).val x →
    ∀ i, (x,t) ∈ A i ↔ (x,Mid (w j.castSucc) (w j.succ) x) ∈ A i

theorem OnGaps.decide [Fintype I] {A : I → Set (E × ℝ)} {w : Fin (n+1) → Slice E}
    (h : OnGaps A w) {x y : E} (same : SameTests (baseTests A w) x y)
    {t u : ℝ} (lo : (w 0).val x ≤ t) (hi : t ≤ (w (Fin.last n)).val x)
    (below : ∀ j, t < (w j).val x ↔ u < (w j).val y)
    (above : ∀ j, (w j).val x < t ↔ (w j).val y < u) (i : I) :
    (x,t) ∈ A i ↔ (y,u) ∈ A i := by
  rcases locate (fun j => (w j).val x) t lo hi with ⟨j,e⟩|⟨j,l,r⟩
  · have e' : (w j).val y = u := le_antisymm
      (le_of_not_gt (fun a => e.le.not_gt ((below j).mpr a)))
      (le_of_not_gt (fun a => e.ge.not_gt ((above j).mpr a)))
    rw [←e,←e']
    exact same_wall same i j
  exact (h x j t l r i).trans ((same_mid same i j.castSucc j.succ).trans
    (h y j u ((above _).mp l) ((below _).mp r) i).symm)

end
end StructureCompetition.ProjectionAxis
