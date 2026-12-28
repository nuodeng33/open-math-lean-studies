module

public import LogRank.MinimalGap

/-! Price a family of arbitrary (possibly nonminimal) tests on
the selector. A basis of the usable tests covers all vertices
except for an all-true square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}
variable {K : Type} [Fintype K] {H : K → Finset (J ⊕ X)}
    {p q s d m : ℕ}

def DataOnly (H : K → Finset (J ⊕ X)) (k : K) := ∀ j, Sum.inl j ∉ H k

def member (H : K → Finset (J ⊕ X)) (x : X) (k : {k // DataOnly H k}) :=
  decide (Sum.inr x ∈ H k.val)

omit [Fintype K] in
theorem entry (c : X ↪ (J → Bool)) (H : K → Finset (J ⊕ X)) (x : X)
    (k : {k // DataOnly H k}) :
    member H x k = failures (gates (read c) (word c)) H x k.val := by
  rw [failures,read_control _ _ _ k.property]
  simp [member]

omit [Fintype K] in
theorem used {x y : X} (hw : Witness (addr g) (gates (read c) (word c)) H x y) :
    ∃ k, member H x k = true := by
  obtain ⟨k,hk,ha⟩ := hw
  use ⟨k,fun _ hj => ha _ hj rfl⟩
  rw [entry c,failures,hk]
  rfl

omit [DecidableEq X] [Fintype X] [Nonempty X] in
theorem column_hits {Y : Type} [Fintype Y] (f : X → Y → Bool) :
    ∃ a : Fin (bitMatrix f).rank → Y, ∀ x y, f x y = true → ∃ i, f x (a i) = true := by
  obtain ⟨a,_,he⟩ := code_columns (bitMatrix f)
  refine ⟨a,fun x y h => ?_⟩
  by_contra! hn
  let L := (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ)
  have hs : Submodule.span ℝ (Set.range (bitMatrix f).col) ≤ L.ker := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change bitMatrix f x (a i) = 0
    simp [hn i]
  have hh : bitMatrix f x y = 0 := hs (Submodule.subset_span (Set.mem_range_self y))
  simp [h] at hh

def HitList (H : K → Finset (J ⊕ X)) (g : X → X → Bool) (a : Fin m → K) :=
  (∀ i, DataOnly H (a i)) ∧ ∀ x y, g x y = false →
    (∃ i, Sum.inr x ∈ H (a i)) ∨ ∃ i, Sum.inr y ∈ H (a i)

theorem bill (hd : Describes g (addr g) (gates (read c) (word c)) H) :
    ∃ m ≤ (bitMatrix (failures (gates (read c) (word c)) H)).rank,
      ∃ a : Fin m → K, HitList H g a := by
  classical
  let _ : Fintype {k // DataOnly H k} := Fintype.ofFinite _
  have he : member H = fun x (k : {k // DataOnly H k}) =>
      failures (gates (read c) (word c)) H x k.val :=
    funext fun x => funext fun k => entry c _ _ _
  have hr : (bitMatrix (member H)).rank ≤
      (bitMatrix (failures (gates (read c) (word c)) H)).rank := by
    rw [he]
    exact rank_pullInputs _ id Subtype.val
  obtain ⟨a,ha⟩ := column_hits (member H)
  refine ⟨_,hr,fun i => (a i).val,fun i => (a i).property,fun x y hxy => ?_⟩
  have hp (v w : X) (hw : Witness (addr g) (gates (read c) (word c)) H v w) :
      ∃ i, Sum.inr v ∈ H (a i).val := by
    obtain ⟨k,hk⟩ := used hw
    obtain ⟨i,hi⟩ := ha _ _ hk
    exact ⟨i,of_decide_eq_true hi⟩
  exact (hd.2 x y hxy).imp (hp x y) (hp y x)

end LogRank.Contexts.Selector
