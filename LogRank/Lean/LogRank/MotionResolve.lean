module

public import LogRank.MotionVertical

/-! Either a large collection of comparisons or the same matrix detector works on many fibers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : Q × G → J → ℝ}

def active (f : X → Q × G → Bool) (A : Finset X) (W : Finset (Q × G))
    (F : G → Matrix J J ℝ) (v : Q × G → J → ℝ) (y : Q × G) :=
  many f A W y ∧ avg univ (fun x => response (F x) (v y)) ≤ 1/32

theorem resolve (hw : Bundle W T b) (hs : S.Nonempty) (hsw : S ⊆ W)
    (hm : W.card ≤ 2^d * S.card) (ht : Detector J f A W S F v) :
    Hit f A T (b+(d+2)+(b+1)+1) ∨
      ∃ U ⊆ S, W.card ≤ 2^(d+2) * U.card ∧ ∀ u ∈ U, active f A W F v u := by
  let g := fun y => avg univ (fun x => response (F x) (v y))
  have hl : avg S g ≤ 1/64 := by
    unfold g
    rw [avg_comm]
    exact avg_le univ_nonempty (fun _ _ => ht.low _)
  let A₀ := S.filter fun y => g y ≤ 1/32
  have hh : S.card ≤ 2*A₀.card :=
    half_good hs (fun y => avg_nonneg fun _ _ => ht.pos _ (v y)) hl
  let P := many f A W
  let D := A₀.filter P
  let C := A₀.filter fun p => ¬P p
  have hv : A₀ ⊆ D ∪ C := by
    intro y hy
    by_cases hp : P y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,hp⟩)
  have comb {a : ℕ} (ha : A₀.card ≤ 2*a) : W.card ≤ 2^(d+2)*a := by
    apply combine hm
    apply (hh.trans (Nat.mul_le_mul_left _ ha)).trans_eq
    rw [← mul_assoc]
    rfl
  have hh' := (card_le_card hv).trans (card_union_le _ _)
  rcases (show A₀.card ≤ 2*D.card ∨ A₀.card ≤ 2*C.card by omega) with h|h
  · exact Or.inr ⟨D,(fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1),comb h,fun u hu =>
      ⟨(mem_filter.mp hu).2,(mem_filter.mp (mem_filter.mp hu).1).2⟩⟩
  exact Or.inl (bad_hit hw (show C ⊆ W from fun _ hy =>
    hsw (mem_filter.mp (mem_filter.mp hy).1).1) (comb h) (fun _ hy => (mem_filter.mp hy).2))

theorem pointwise (ht : Detector J f A W S F v) (hu : U ⊆ S)
    (hv : ∀ u ∈ U, active f A W F v u) (a : Q)
    (ha : (over W a).Nonempty) (ha' : (over U a).Nonempty) :
    1/8 ≤ read (over U a) (fun y => v (a,y)) (smooth (over W a) F) 0 := by
  apply frequent_read ha' ha (fun y z => balanced f A (size f A W) (a,y) (a,z))
    (fun y hy => (hv _ (over_mem.mp hy)).1) _ ht.pos
  exact fun y hy z hz he => ht.high _ (hu (over_mem.mp hy)) z hz he

end LogRank.Motion
