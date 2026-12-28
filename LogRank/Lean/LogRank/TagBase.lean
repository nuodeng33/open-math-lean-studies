module

public import LogRank.LiftSchedule

/-! Word coordinates before and after adding separate real markers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

def tagKey (J : Type) : Key Z d ↪ Key (Z ⊕ J) d where
  toFun w := ⟨w.val.map Sum.inl,by rw [List.length_map]; exact w.property⟩
  inj' := by
    intro u v h
    apply Subtype.ext
    exact (List.map_injective_iff.mpr Sum.inl_injective) (congrArg Subtype.val h)

def up (J : Type) (p : Key Z d → ℝ) := Rounds.place (tagKey J) p

def down (p : Key (Z ⊕ J) d → ℝ) : Key Z d → ℝ := p ∘ tagKey J

theorem up_key (J : Type) (p : Key Z d → ℝ) (w : Key Z d) :
    up J p (tagKey J w) = p w := Rounds.place_at _ _ _

theorem up_degree (J : Type) {p : Key Z d → ℝ} (hp : DegreeLE p k) :
    DegreeLE (up J p) k := by
  intro w hw
  by_cases h : w ∈ Set.range (tagKey (Z := Z) (d := d) J)
  · obtain ⟨a,rfl⟩ := h
    rw [up_key]
    exact hp a (by simpa only [tagKey,Function.Embedding.coeFn_mk,List.length_map] using hw)
  exact Rounds.place_out _ _ h

theorem down_degree {p : Key (Z ⊕ J) d → ℝ} (hp : DegreeLE p k) :
    DegreeLE (down p) k := by
  intro w hw
  exact hp _ (by simpa only [tagKey,Function.Embedding.coeFn_mk,List.length_map] using hw)

theorem down_eval (z : Z ⊕ J → ℝ) :
    down (Jet.eval (d := d) z) = Jet.eval (fun i => z (.inl i)) := by
  funext w
  simp only [down,Function.comp_apply,tagKey,Function.Embedding.coeFn_mk,Jet.eval,
    List.map_map,Function.comp_def]

theorem tagged_word (w : List (Z ⊕ J)) (a : Z → ℝ)
    (h : (w.map (Sum.elim a (0 : J → ℝ))).prod ≠ 0) :
    ∃ u : List Z, u.map Sum.inl = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons z w ih =>
    rw [List.map_cons,List.prod_cons] at h
    cases z with
    | inl z =>
      obtain ⟨u,rfl⟩ := ih (right_ne_zero_of_mul h)
      exact ⟨z :: u,rfl⟩
    | inr j => simp at h

theorem up_eval_zero (J : Type) (a : Z → ℝ) :
    Jet.eval (d := d) (Sum.elim a (0 : J → ℝ)) = up J (Jet.eval a) := by
  funext w
  by_cases h : w ∈ Set.range (tagKey (Z := Z) (d := d) J)
  · obtain ⟨u,rfl⟩ := h
    rw [up_key]
    exact congrFun (down_eval (d := d) (Sum.elim a (0 : J → ℝ))) u
  rw [up,Rounds.place_out _ _ h]
  by_contra! he
  obtain ⟨u,hu⟩ := tagged_word w.val a he
  exact h ⟨⟨u,by rw [← List.length_map (f := Sum.inl (β := J))]; exact hu ▸ w.property⟩,
    Subtype.ext hu⟩

end LogRank.NilTest
