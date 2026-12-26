module

public import RankCompetition.TR05.GrowthNormalized

/-!
Assemble the collision block and all ordinary tangents at the same
real parameter in the original Segre chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}


variable (p : Full n) {I : Type}
abbrev Height (p : Full n) (S : Finset (Fin d)) := Fintype.card (Coord p S)

theorem exists_free (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card)
    (hs : (k + 2 * Height p S) * (Height p S + 1) < Fintype.card (Cell n S)) :
    ∃ x : Fin k → Raw n S, (∀ i, Nonvanishing (x i)) ∧
      Function.Injective (assemble (reduced p) x) ∧
      (jet (chart p S)).range ⊓ (assemble (reduced p) x).range = ⊥ := by
  apply ample p (jet (chart p S)).range (k + 2 * Height p S + 1)
  · intro j hj
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)) hs
  · unfold Height; omega
  · rw [LinearMap.finrank_range_of_inj (jet_injective p hn hd)]
    simp only [finrank_prod,finrank_pi,Module.finrank_self,Height]
    omega

theorem resolves (H : Labels I) (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card)
    (hs : (H.s.card + 2 * Height p S) * (Height p S + 1) < Fintype.card (Cell n S)) :
    ∃ y : I → Coord p S → ℝ, ∀ z t, Radix.Data (chart p S) H y z t →
      (z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ z i = 0 := by
  let k := H.s.card
  let C := chart p S
  let e : ↥H.s ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  obtain ⟨x,hx,hi,he⟩ := exists_free p hn hd hs
  let y (i : I) := if h : i ∈ H.s then point p (x (e ⟨i,h⟩)) else if i = H.a then 1 else 0
  have ha : y H.a = 1 := by simp [y,H.ha]
  have hb : y H.b = 0 := by simp [y,H.hb,H.ne.symm]
  refine ⟨y,?_⟩
  intro z t h
  let w := (t H.b,z H.a,z H.b)
  let u (i : Fin k) := motion p (x i) (t (e.symm i)) (z (e.symm i))
  have hh : jet C w + assemble (reduced p) x u = 0 := by
    have eq : assemble (reduced p) x u = ∑ i ∈ H.s, C.coeff y z t i := by
      rw [assemble_apply,sum_subtype H.s (fun _ => Iff.rfl),← Equiv.sum_comp e]
      refine sum_congr rfl ?_
      intro i _
      have hy : y i = point p (x (e i)) := by simp [y,i.property]
      simp only [u,Equiv.symm_apply_apply,motion_apply p (hx _),Chart.coeff,hy,C]
    rw [eq,show jet C w = C.head H y z t from jet_of_pair C ha hb z t]
    exact funext fun q => by simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] using h q
  have hm : jet C w ∈ (jet C).range ⊓ (assemble (reduced p) x).range := by
    refine ⟨LinearMap.mem_range_self _ _,?_⟩
    rw [eq_neg_of_add_eq_zero_left hh]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
  change (jet C).range ⊓ (assemble (reduced p) x).range = ⊥ at he
  rw [he] at hm
  change jet C w = 0 at hm
  have hw : w = 0 := jet_injective p hn hd (hm.trans (map_zero _).symm)
  rw [hm,zero_add] at hh
  have hu : u = 0 := hi (hh.trans (map_zero _).symm)
  refine ⟨⟨congrArg (fun q => q.2.1) hw,congrArg (fun q => q.2.2) hw,
    congrArg Prod.fst hw⟩,?_⟩
  intro i hi'
  let j : H.s := ⟨i,hi'⟩
  simpa only [Equiv.symm_apply_apply,j] using motion_kernel p (hx (e j))
    (t (e.symm (e j))) (z (e.symm (e j))) (congrFun hu (e j))

end Growth
end RankCompetition.TR05.Group
