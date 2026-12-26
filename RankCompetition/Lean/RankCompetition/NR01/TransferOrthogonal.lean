module

public import RankCompetition.NR01.TransferSignSpace
public import RankCompetition.NR01.TransferChainHeights
public import RankCompetition.NR01.TransferCountOutputs

/-! A finite signed version of the reflection criterion. Every
subset gives one output, even for a singular linear system. A
subset is retained if some solution also satisfies the signs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback

variable {n r : ℕ}

def table (R : Mirror r) (A : Finset (Fin r)) : Triple :=
  let h := (signed_exists R A).choose_spec
  ((signed_exists R A).choose,
    h.choose,h.choose_spec.choose)

def Accepted (R : Mirror r) (A : Finset (Fin r)) :=
  ∃ z h u v, Signed R A z h u v ∧ ∀ i, 0 ≤ flip A z i

variable {R : Mirror r} {A B : Finset (Fin r)}

lemma table_spec (R : Mirror r) (A : Finset (Fin r)) :
    LinearOut R A (table R A).1 (table R A).2.1 (table R A).2.2 :=
  (signed_exists R A).choose_spec.choose_spec.choose_spec

lemma table_rule (R : Mirror r) (h : A ⊆ B) :
    ((table R A).1 - (table R B).1)^2 +
    ((table R A).2.1 - (table R B).2.1)^2 +
    ((table R A).2.2 - (table R B).2.2)^2 =
      2*((table R B).1 - (table R A).1) :=
  (table_spec R A).distance (table_spec R B) h

lemma table_height (R : Mirror r) : Monotone (fun A => (table R A).1) :=
  fun _ _ h => (table_spec R _).height (table_spec R _) h

lemma table_chain (R : Mirror r) {C D E : Finset (Fin r)}
    (ha : A ⊆ B) (hb : B ⊆ C) (hc : C ⊆ D) (hd : D ⊆ E) :
    (table R A).1 = (table R B).1 ∨ (table R B).1 = (table R C).1 ∨
    (table R C).1 = (table R D).1 ∨ (table R D).1 = (table R E).1 :=
  (table_spec R A).length (table_spec R B) (table_spec R C)
    (table_spec R D) (table_spec R E) ha hb hc hd

lemma table_solutions (R : Mirror r) : solutions R = table R '' {A | Accepted R A} := by
  ext p
  rcases p with ⟨h,u,v⟩
  constructor
  · rintro ⟨z,hz⟩
    let A := univ.filter fun i => 0 ≤ z i
    have hs : Signed R A z h u v := hz.signed (fun i =>
      ⟨fun hi => mem_filter.mpr ⟨mem_univ _,hi.le⟩,fun hi => (mem_filter.mp hi).2⟩)
    have hp (i) : 0 ≤ flip A z i := by
      by_cases hi : 0 ≤ z i
      · simp [flip,A,hi]
      simp [flip,A,hi,(not_le.mp hi).le]
    refine ⟨A,⟨z,h,u,v,hs,hp⟩,?_⟩
    have hh := (table_spec R A).unique (show LinearOut R A h u v from ⟨z,hs⟩)
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  rintro ⟨A,⟨z,g,a,b,hs,hp⟩,he⟩
  have hh := (show LinearOut R A g a b from ⟨z,hs⟩).unique (table_spec R A)
  rw [he] at hh
  change g = h ∧ a = u ∧ b = v at hh
  obtain ⟨rfl,rfl,rfl⟩ := hh
  have heq : flip A z = fun i => |z i| := by
    funext i
    have hi := hp i
    by_cases hm : i ∈ A
    · simp only [flip,hm,ite_true] at hi ⊢
      exact (abs_of_nonneg hi).symm
    simp only [flip,hm,ite_false,neg_nonneg] at hi ⊢
    exact (abs_of_nonpos hi).symm
  exact ⟨z,by rw [Responds,← heq];exact hs⟩

theorem orthogonal_iff (hn : 3 ≤ n) :
    Factors (slack n) r ↔
      ∃ R : Mirror r, table R '' {A | Accepted R A} = Set.range (outputs n) := by
  rw [spectrum_iff hn]
  refine exists_congr fun R => ?_
  rw [← table_solutions]
  refine ⟨Spectrum.range,?_⟩
  intro he h u v
  change (h,u,v) ∈ solutions R ↔ _
  rw [he]
  constructor
  · rintro ⟨i,hi⟩
    rcases i with i|i|(_|_) <;> simp only [outputs,Prod.mk.injEq] at hi <;>
      obtain ⟨rfl,rfl,rfl⟩ := hi
    · exact .inl ⟨rfl,i,rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,i,rfl,rfl⟩)
    · exact .inr (.inr ⟨Or.inr rfl,rfl,rfl⟩)
    exact .inr (.inr ⟨Or.inl rfl,rfl,rfl⟩)
  rintro (⟨rfl,i,rfl,rfl⟩|⟨rfl,i,rfl,rfl⟩|⟨e,rfl,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  rcases e with rfl|rfl
  · exact ⟨.inr (.inr true),rfl⟩
  exact ⟨.inr (.inr false),rfl⟩

end RankCompetition.NR01.Transfer.Feedback
