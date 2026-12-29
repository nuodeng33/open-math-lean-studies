module

public import LogRank.MotionRetain

/-! A large rectangular row set on which many within-orbit comparisons all have the same bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × Y → Bool}
  {W U S : Finset (Q × Y)}
variable {E : Finset ((Q × Y) × Y)} {a : Bool}

def tip (p : (Q × Y) × Y) : Q × Y := (p.1.1,p.2)

def AtRows (f : X → Q × Y → Bool) (R : Finset X) (E : Finset ((Q × Y) × Y))
    (a : Bool) := ∀ x ∈ R, ∀ p ∈ E, (f x p.1 ^^ f x (tip p)) = a

def Hit [Fintype Y] (f : X → Q × Y → Bool) (A : Finset X) (T : Finset Q) (d : ℕ) :=
  ∃ R ⊆ A, ∃ E : Finset ((Q × Y) × Y), ∃ a : Bool,
    A.card ≤ 2^d * R.card ∧ T.card * (Fintype.card Y)^2 ≤ 2^d * E.card ∧
    (∀ p ∈ E, p.1.1 ∈ T) ∧ AtRows f R E a

theorem same_bit {x y a : Bool} (h : (x ^^ y) ≠ a) : (x ^^ y) = !a := by
  revert x y a
  decide

theorem silence (ha : ∀ p ∈ E, p.1 ∈ W) (hz : ∀ p ∈ E, tip p ∈ W)
    (he : ∀ p ∈ E, 2*size f A W * (side f A p.1 (tip p) a).card ≤ A.card) :
    ∃ R ⊆ A, A.card ≤ 2*R.card ∧ AtRows f R E (!a) := by
  let M := Matrix.of fun x : A => fun p : E => contrast f A p.val.1 (tip p) a x
  have hdim : M.rank ≤ size f A W := by
    rw [← Matrix.finrank_span_range_col,size,← Matrix.finrank_span_range_col]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact contrast_mem f A (ha _ p.property) (hz _ p.property) a
  obtain ⟨c,_,hc⟩ := code_columns M
  let D i := side f A (c i).val.1 (tip (c i)) a
  let R := univ.biUnion D
  have hr : 2 * R.card ≤ A.card :=
    sparse_union D (by rw [Fintype.card_fin]; exact hdim) (fun i => he _ (c i).property)
  refine ⟨A \ R,sdiff_subset,?_,?_⟩
  · have hu : A ⊆ (A \ R) ∪ R := by intro x hx; simp [hx]
    have ht := (card_le_card hu).trans (card_union_le _ _)
    omega
  intro x hx p hp
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  let l := LinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) (⟨x,hx'⟩ : A)
  have hs : Submodule.span ℝ (Set.range M.col) ≤ l.ker := by
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (contrast_zero f A (c i).val.1 (tip (c i)) a ⟨x,hx'⟩).mpr
    exact fun hh => hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx',hh⟩⟩)
  exact same_bit ((contrast_zero f A p.1 (tip p) a ⟨x,hx'⟩).mp (LinearMap.mem_ker.mp
    (hs (Submodule.subset_span (Set.mem_range_self (⟨p,hp⟩ : E))))))

theorem silence_all (ha : ∀ p ∈ E, p.1 ∈ W) (hz : ∀ p ∈ E, tip p ∈ W)
    (he : ∀ p ∈ E, ¬ balanced f A (size f A W) p.1 (tip p)) :
    ∃ R ⊆ A, ∃ D ⊆ E, ∃ a, A.card ≤ 2*R.card ∧ E.card ≤ 2*D.card ∧ AtRows f R D a := by
  let flag (p : (Q × Y) × Y) (a : Bool) :=
    2 * size f A W * (side f A p.1 (tip p) a).card ≤ A.card
  have hx (p) (hp : p ∈ E) : ∃ a, flag p a := by
    have h := he _ hp
    unfold balanced at h
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,hb.le⟩
  let b p := if h : p ∈ E then (hx p h).choose else false
  obtain ⟨a,hm⟩ := predominant E b
  let D := E.filter fun p => b p = a
  have hs : D ⊆ E := filter_subset _ _
  have hh (p) (hp : p ∈ D) : flag p a := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    rw [← hb]
    simpa only [b,hp,↓reduceDIte] using (hx p hp).choose_spec
  obtain ⟨R,hr,hl,hc⟩ := silence (fun _ h => ha _ (hs h)) (fun _ h => hz _ (hs h)) hh
  exact ⟨R,hr,D,hs,!a,hl,hm,hc⟩

end LogRank.Motion
