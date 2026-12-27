module

public import StructureCompetition.RealProjection.Predicates

/-! Elimination of one existential or universal real quantifier. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem split_polynomial {f : E × ℝ → ℝ} (hf : IsPoly f) :
    ∃ p : (PolyRing E)[X], ∀ x t, value (point x) t p = f (x,t) := by
  induction hf with
  | const c =>
    refine ⟨C ⟨fun _ => c,IsPoly.const c⟩,?_⟩
    intro x t
    rw [value,map_C,eval_C]
    rfl
  | linear l =>
    let u := l.comp (LinearMap.inl ℝ E ℝ)
    let a := l (0,1)
    refine ⟨C ⟨u,IsPoly.linear u⟩ + C (⟨fun _ => a,IsPoly.const a⟩ : PolyRing E)*X,?_⟩
    intro x t
    rw [value,eval_map,eval₂_add,eval₂_C,eval₂_mul,eval₂_C,eval₂_X]
    change l (x,0) + l (0,1)*t = l (x,t)
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
    simp
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun x t => by dsimp only; rw [← hp x t,← hq x t]; simp only [value,Polynomial.map_add,eval_add]⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p*q,fun x t => by dsimp only; rw [← hp x t,← hq x t]; simp only [value,Polynomial.map_mul,eval_mul]⟩

theorem Agrees.symm {R : Type*} [CommRing R] {S : Finset R} {x y : R →+* ℝ}
    (h : Agrees S x y) : Agrees S y x := fun q hq => (h q hq).symm

namespace Semi

variable {P : E × ℝ → Prop}

theorem exists_real (h : Semi P) : Semi (fun x => ∃ t, P (x,t)) := by
  obtain ⟨S,hS⟩ := h
  choose poly he using (fun q : PolyRing (E × ℝ) =>
    split_polynomial (f := q.val) q.property)
  obtain ⟨tests,ht⟩ := project (S.image poly)
  have send (x y : E) (hs : Agrees tests (point x) (point y)) :
      (∃ t, P (x,t)) → ∃ s, P (y,s) := by
    rintro ⟨t,hp⟩
    obtain ⟨u,hu⟩ := ht _ _ hs t
    refine ⟨u,(hS (x,t) (y,u) ?_).mp hp⟩
    intro q hq
    have hg := hu _ (Finset.mem_image_of_mem poly hq)
    rw [he,he] at hg
    exact hg
  exact ⟨tests,fun x y ht => ⟨send x y ht,send y x ht.symm⟩⟩

theorem forall_real (h : Semi P) : Semi (fun x => ∀ t, P (x,t)) :=
  h.neg.exists_real.neg.congr (by simp)

end Semi

end

end StructureCompetition.RealProjection
