module

public import RankCompetition.TR05.JetTerminalTogetherPoly

/-!
Propagate both the full front projection and the total dimension through the
same parameter family. The local witnesses can have different seed lists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit RankCompetition.TR05.Group

section

variable {I A B : Type} [Fintype A] [Fintype B]
variable (D : Cycle I) (a : ℕ) (i : I)

theorem Cycle.firm_view (z : I → Seed A B) :
    View (D.n i) (D.n (D.f i)) (D.n (D.last i)) (D.excess a i)
      (D.excess a (D.f i)) (z i) (z (D.f i)) (z (D.last i)) (firm (D.test a i) z) := by
  have h (t : I → Seed A B) :
      View (D.n i) (D.n (D.f i)) (D.n (D.last i)) (D.excess a i)
        (D.excess a (D.f i)) (t i) (t (D.f i)) (t (D.last i)) (D.test a i t) :=
    base _ _ _ _ _ _ _ _
  constructor
  · intro p hp v
    exact ⟨fun t => (0,outer (dx (t (D.last i)) p) v),
      PMap.prod (.const 0) (Layout.play (Sections.left _ _) (fun _ => .const _)),
      rfl, fun t => (h t).ownX _ hp v⟩
  · intro p hp v
    exact ⟨fun t => (0,outer v (dy (t (D.last i)) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.right _ _)),
      rfl, fun t => (h t).ownY _ hp v⟩
  · intro p q hp
    exact ⟨fun t => (0,mainCell (t (D.f i)) p q),
      PMap.prod (.const 0) (Sections.main _ _ _), rfl, fun t => (h t).cell _ _ hp⟩
  · intro p q hp hq
    exact ⟨fun t => (0,mainCell (t (D.f i)) (p+1) q - mainCell (t (D.f i)) p (q+1)),
      PMap.prod (.const 0) (PMap.sub (Sections.main _ _ _) (Sections.main _ _ _)),
      rfl, fun t => (h t).step _ _ hp hq⟩
  · intro hv p hp v
    exact ⟨fun t => (0,outer v (upto (dy (t (D.f i))) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.sum_right _ _)),
      rfl, fun t => (h t).spread hv _ hp v⟩
  · intro p hp
    exact ⟨fun t => (0,line (t i) p), PMap.prod (.const 0) (Sections.radial _ _),
      rfl, fun t => (h t).radial _ hp⟩
  · intro hu x
    exact ⟨fun _ => (x,0), .const _, rfl, fun t => (h t).fill hu x⟩
  · intro p hp q
    exact ⟨fun t => (stamp (t (D.f i)) p q,0), PMap.prod (Sections.ticket _ _ _) (.const 0),
      rfl, fun t => (h t).ticket _ hp q⟩
  · intro hu p q hp
    exact ⟨fun t => pair (t i) p q, Sections.joined _ _ _, rfl,
      fun t => (h t).whole hu p q hp⟩
  · intro hu p q v hp hq
    exact ⟨fun t => pair (t i) p q - pair (t i) (D.n i-1) v,
      PMap.sub (Sections.joined _ _ _) (Sections.joined _ _ _), rfl,
      fun t => (h t).cut hu p q v hp hq⟩

theorem Cycle.firm_test (z : I → Seed A B) :
    D.test a i z ≤ firm (D.test a i) z :=
  fun _ h => h _ (D.firm_view a i z)

theorem Cycle.firm_front (z : I → Seed A B) :
    front (D.test a i z) ≤ firm (fun t => front (D.test a i t)) z := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,he,hm⟩ := D.firm_test a i z hx
  exact ⟨fun t => (g t).1, PMap.fst.comp hg, congrArg Prod.fst he,
    fun t => ⟨g t,hm t,rfl⟩⟩

end

theorem together {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (D : Cycle I) (a : ℕ) (c : I → ℕ)
    (h : ∀ i : I, ∃ z : I → Seed A B, front (D.test a i z) = ⊤ ∧
      finrank ℝ (Aux A (D.n i)) + c i ≤ finrank ℝ (D.test a i z)) :
    ∃ z : I → Seed A B, ∀ i, front (D.test a i z) = ⊤ ∧
      finrank ℝ (Aux A (D.n i)) + c i ≤ finrank ℝ (D.test a i z) := by
  choose x hx using h
  let e := Fintype.linearCombination ℝ x
  have hp (j : I) : e (Pi.single j 1) = x j := by
    simp [e, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  have good (j : I) : General (fun t => front (D.test a j (e t)) = ⊤ ∧
      finrank ℝ (Aux A (D.n j)) + c j ≤ finrank ℝ (D.test a j (e t))) := by
    have hf := firm_along (fun z => front (D.test a j z)) e (Pi.single j 1)
    have ht := firm_along (D.test a j) e (Pi.single j 1)
    rw [hp] at hf ht
    refine (hf.and ht).mono ?_
    rintro t ⟨h₁,h₂⟩
    have h₃ := (Submodule.finrank_mono (D.firm_front a j (x j))).trans h₁
    rw [(hx j).1, finrank_top] at h₃
    exact ⟨Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm h₃),
      (hx j).2.trans ((Submodule.finrank_mono (D.firm_test a j (x j))).trans h₂)⟩
  obtain ⟨t,ht⟩ := (General.all univ (P:=fun j t => front (D.test a j (e t)) = ⊤ ∧
      finrank ℝ (Aux A (D.n j)) + c j ≤ finrank ℝ (D.test a j (e t))) (fun j _ => good j)).some
  exact ⟨e t,fun j => ht j (mem_univ j)⟩

end RankCompetition.TR05.Jet.Terminal
