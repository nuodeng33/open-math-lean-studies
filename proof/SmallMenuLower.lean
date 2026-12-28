module
public import MessageDedup
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set Real Metric
noncomputable section

/-- No collection of at most s words in s dimensions beats one half. -/
theorem small_menu_half {s : ℕ} (hs : 0<s) (T:Finset (Word s)) (ht:T.Nonempty) (hcard:T.card≤s) :
    1/2 ≤ sSup (cubeValues T ht) := by
  by_contra! h
  let E:=sSup (cubeValues T ht)
  let c:=1-2*E
  have hc : 0<c := by dsimp [c,E];linarith
  have box := (convex_hull_criterion hs T ht h.le).mp (le_refl E)
  have inside : Metric.ball 0 c ⊆ menuHull T := by
    intro x hx;apply box
    intro i
    have a := (dist_pi_lt_iff hc).mp (Metric.mem_ball.mp hx) i
    simpa [Real.dist_eq] using a.le
  have nonempty : (interior (menuHull T)).Nonempty :=
    ⟨0,interior_maximal inside Metric.isOpen_ball (Metric.mem_ball_self hc)⟩
  have full := affineSpan_eq_top_of_nonempty_interior nonempty
  have rank : ((↑T:Set (Word s)).encard) ≤ Module.finrank ℝ (Fin s → ℝ) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    simpa using (show (T.card:ℕ∞) ≤ (s:ℕ∞) by exact_mod_cast hcard)
  exact affineSpan_image_ne_top_of_encard_le_finrank ℝ rank vertex full

/-- For one word, the opposite input disagrees in every bit for all normalized weights. -/
theorem singleton_loss_one {s:ℕ} (hs:0<s) (τ:Word s) :
    sSup (cubeValues {τ} (singleton_nonempty τ))=1 := by
  let T:Finset (Word s):={τ}
  have ht:T.Nonempty := singleton_nonempty τ
  apply le_antisymm
  · apply (exists_good_word_iff hs T ht 1).mpr; intro σ w wn wm
    refine ⟨τ,mem_singleton_self _,?_⟩
    rw [←wm];unfold disagreement
    apply sum_le_sum;intro i _;split <;> simp_all
  · let σ : Word s := fun i=> !(τ i)
    let w (_:Fin s) : ℝ := 1/s
    have hs' : (0:ℝ)<s := by exact_mod_cast hs
    have hm : (∑i,w i)=1 := by simp [w,div_eq_mul_inv,hs'.ne']
    have e : disagreement w σ τ=1 := by
      have hn (i:Fin s) : σ i≠τ i := by dsimp [σ];cases τ i <;> decide
      simpa [disagreement,hn] using hm
    have x := (exists_good_word_iff hs T ht _).mp le_rfl σ w (fun i=>by dsimp [w];positivity) hm
    obtain ⟨a,ha,h⟩:=x; have : a=τ := mem_singleton.mp ha
    rwa [this,e] at h
#print axioms small_menu_half
#print axioms singleton_loss_one
end
end StructureCompetition.Angular.WeightedCube
