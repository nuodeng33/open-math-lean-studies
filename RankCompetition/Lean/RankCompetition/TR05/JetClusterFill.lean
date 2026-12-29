module

public import RankCompetition.TR05.JetClusterView

/-!
Insert every unused radial list with all previously assigned columns retained.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Plan
variable [Fintype T] {D : Plan I T} {i : I}

theorem maintain {z y : T → Seed A B}
    (hs : ∀ t∈D.used i, z t = y t)
    (hz : ∀ t, z t=y t ∨ z t=0) : D.least i z ≤ D.least i y := by
  have h := D.use_all i y
  have ho (t) (he : D.src t = i) := hs t (by simp [used,own,he])
  have hf (t) (he : D.f (D.src t)=i) := hs t (by simp [used,first,he])
  intro x hx
  apply hx
  constructor
  · intro t p hp
    rcases hz t with h₀|h₀
    · rw [h₀]; exact h.line t p hp
    have he : line (0 : Seed A B) p = 0 := by ext; simp [line,term]
    rw [h₀,he]
    exact Submodule.zero_mem _
  · intro t he; rw [ho t he];exact h.ownX t he
  · intro t he; rw [ho t he];exact h.ownY t he
  · intro t u ht hu; rw [hf t ht,hf u hu]; exact h.main _ _ ht hu
  intro t he p q hp hq
  rw [hs t (mem_union_right _ ((D.last_iff i t).mpr ⟨he,by omega⟩))]
  exact h.side _ he p q hp hq

variable [Fintype A] [Fintype B]

theorem fill (D : Plan I T) (i : I) (z : T → Seed A B)
    (S : Finset T) (hs : ∀ t ∈ S, t ∉ D.used i) (hz : ∀ t∈S, z t=0)
    (hd : d ≤ finrank ℝ (D.least i z))
    (hw : d + ∑ t ∈ S, D.n t ≤ Fintype.card A * Fintype.card B) :
    ∃ y : T → Seed A B, d + ∑ t∈S, D.n t ≤ finrank ℝ (D.least i y) ∧ ∀ t∉S, y t=z t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,by simpa,fun _ _ => rfl⟩
  | @insert t S ht ih =>
    rw [sum_insert ht] at hw ⊢
    obtain ⟨y,hy,he⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      (fun j hj => hz j (mem_insert_of_mem hj)) (by omega)
    obtain ⟨U,hu,hk⟩ := smaller _ hy
    obtain ⟨v,V,hV,hv⟩ := grow U (D.n t) (by omega)
    let w := Function.update y t v
    have same (s) (hne : s ≠ t) : w s=y s := Function.update_of_ne hne _ _
    have hm : D.least i y ≤ D.least i w := by
      apply maintain
      · intro s hp
        exact (same s (fun e => hs t (mem_insert_self ..) (e ▸ hp))).symm
      intro s
      by_cases e : s=t
      · subst s;exact Or.inr ((he t ht).trans (hz t (mem_insert_self ..)))
      exact Or.inl (same s e).symm
    refine ⟨w,?_,?_⟩
    · have he' : w t=v := Function.update_self ..
      have hh := Submodule.finrank_mono
        (hv _ (hu.trans hm) (by rw [← he'];exact (D.use_all i w).line t))
      rw [hV,hk] at hh
      omega
    intro s hs'
    rw [mem_insert] at hs'
    exact (same s (fun e => hs' (Or.inl e))).trans (he s (fun e => hs' (Or.inr e)))

end Plan

end Cluster

end RankCompetition.TR05.Jet
