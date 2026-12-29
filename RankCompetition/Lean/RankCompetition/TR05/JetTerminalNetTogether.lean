module

public import RankCompetition.TR05.JetTerminalNetView
public import RankCompetition.TR05.JetTerminalTogetherPoly

/-!
Use the same primary and final data for all rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable {T : Type}

def repeatCol (T : Type) (N : ℕ) (B : Type) :
    Aux A N × Grid A B →ₗ[ℝ] Board T A N × Grid A B where
  toFun x := (fun _ => x.1,x.2)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def spreadCol [DecidableEq T] (s : T) (N : ℕ) (B : Type) :
    Aux A N →ₗ[ℝ] Board T A N × Grid A B :=
  (LinearMap.inl ..).comp (LinearMap.single ℝ (fun _ : T => Aux A N) s)

section
variable [Fintype A] [Fintype B]
open Sections

omit [Fintype B] in
theorem showList (i : I) (N p : ℕ) :
    PMap (fun z : I → Seed A B => list N (z i) p) := by
  apply poly_pi
  intro x
  dsimp only [list]
  split
  · exact sum_left i _ x.1
  exact .const _

variable (D : Net I) (i : I)

theorem firm_view (z : I → Seed A B) : D.View i z (firm (D.test i) z) := by
  constructor
  · intro p hp v
    exact ⟨fun t => (0,outer (dx (t (D.f i)) p) v),
      PMap.prod (.const 0) (Layout.play (Sections.left _ _) (fun _ => .const _)),
      rfl, fun t => (D.base i t).ownX _ hp v⟩
  · intro p hp v
    exact ⟨fun t => (0,outer v (dy (t (D.f i)) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.right _ _)),
      rfl, fun t => (D.base i t).ownY _ hp v⟩
  · intro s hs p hp v
    exact ⟨fun t => (0,outer v (dy (t s) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.right _ _)),
      rfl, fun t => (D.base i t).spread s hs _ hp v⟩
  · intro s p hp
    exact ⟨fun t => (0,line (t s) p), PMap.prod (.const 0) (Sections.radial _ _),
      rfl, fun t => (D.base i t).radial s _ hp⟩
  · intro s p hp q
    exact ⟨fun t => spreadCol s (D.n i) B (outer (dx (t s.val) p) (basisPoint q)),
      (PMap.linear _).comp (poly_pi (fun p' : A × Fin (D.n i) =>
        (Sections.left (B:=B) s.val p p'.1).mul (.const (basisPoint q p'.2)))),rfl,
      fun t => (D.base i t).ticket s _ hp q⟩
  · intro s p hp
    exact ⟨fun t => spreadCol s (D.n i) B (list (D.n i) (t i) p),
      (PMap.linear _).comp (showList i (D.n i) p),rfl, fun t => (D.base i t).initial s _ hp⟩
  · intro p q hp
    exact ⟨fun t => repeatCol (↥(D.F i)) (D.n i) B (pair (t i) p q),
      (PMap.linear _).comp (Sections.joined _ _ _), rfl, fun t => (D.base i t).whole _ _ hp⟩
  · intro p q v hp hq
    exact ⟨fun t => repeatCol (↥(D.F i)) (D.n i) B (pair (t i) p q) -
        repeatCol (↥(D.F i)) (D.n i) B (pair (t i) (D.n i-1) v),
      PMap.sub ((PMap.linear _).comp (Sections.joined _ _ _))
        ((PMap.linear _).comp (Sections.joined _ _ _)),
      rfl, fun t => (D.base i t).cut _ _ _ hp hq⟩

theorem firm_test (z : I → Seed A B) :
    D.test i z ≤ firm (D.test i) z :=
  fun _ h => h _ (D.firm_view i z)

theorem firm_front (z : I → Seed A B) :
    front (D.test i z) ≤ firm (fun t => front (D.test i t)) z := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,he,hm⟩ := D.firm_test i z hx
  exact ⟨fun t => (g t).1, PMap.fst.comp hg, congrArg Prod.fst he,
    fun t => ⟨g t,hm t,rfl⟩⟩

end

theorem together {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (D : Net I) (c : I → ℕ)
    (h : ∀ i : I, ∃ z : I → Seed A B, front (D.test i z) = ⊤ ∧
      finrank ℝ (Board (↥(D.F i)) A (D.n i)) + c i ≤ finrank ℝ (D.test i z)) :
    ∃ z : I → Seed A B, ∀ i, front (D.test i z) = ⊤ ∧
      finrank ℝ (Board (↥(D.F i)) A (D.n i)) + c i ≤ finrank ℝ (D.test i z) := by
  choose x hx using h
  let e := Fintype.linearCombination ℝ x
  have hp (j : I) : e (Pi.single j 1) = x j := by
    simp [e, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  have good (j : I) : General (fun t => front (D.test j (e t)) = ⊤ ∧
      finrank ℝ (Board (↥(D.F j)) A (D.n j)) + c j ≤ finrank ℝ (D.test j (e t))) := by
    have hf := firm_along (fun z => front (D.test j z)) e (Pi.single j 1)
    have ht := firm_along (D.test j) e (Pi.single j 1)
    rw [hp] at hf ht
    refine (hf.and ht).mono ?_
    rintro t ⟨h₁,h₂⟩
    have h₃ := (Submodule.finrank_mono (D.firm_front j (x j))).trans h₁
    rw [(hx j).1, finrank_top] at h₃
    exact ⟨Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm h₃),
      (hx j).2.trans ((Submodule.finrank_mono (D.firm_test j (x j))).trans h₂)⟩
  obtain ⟨t,ht⟩ := (General.all univ (P:=fun j t => front (D.test j (e t)) = ⊤ ∧
      finrank ℝ (Board (↥(D.F j)) A (D.n j)) + c j ≤ finrank ℝ (D.test j (e t))) (fun j _ => good j)).some
  exact ⟨e t,fun j => ht j (mem_univ j)⟩

end Net

end Terminal

end RankCompetition.TR05.Jet
