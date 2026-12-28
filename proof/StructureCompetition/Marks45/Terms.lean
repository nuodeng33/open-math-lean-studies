module

public import StructureCompetition.Marks45.PrefixForms

/-!
# Expansion of signed expressions with controlled weighted degree

NIL-SECANT-44-CHECK.md §7. Expansion remembers each occurrence
of a monomial separately. Terms are added after evaluating their
coefficient, so no uniqueness assumption on the input generators is needed.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def Term.apply (t U : ℝ[X]) (s : TableEntries) (z : Chart) (a : Term) :=
  C (specialize s z a.scalar)*(t^a.i*U^a.j)

def sumTerms (t U : ℝ[X]) (s : TableEntries) (z : Chart) (l : List Term) :=
  (l.map (Term.apply t U s z)).sum

theorem Formula.bound (p : Formula) : ∀ a ∈ p.terms, a.weight ≤ p.limit := by
  induction p with
  | scalar u => simp [terms,Term.weight,limit]
  | quart => simp [terms,Term.weight,limit]
  | lin => simp [terms,Term.weight,limit]
  | sum p q hp hq =>
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (hp a h).trans (le_max_left ..)
    exact (hq a h).trans (le_max_right ..)
  | product p q hp hq =>
    intro a ha
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    apply le_trans _ (Nat.add_le_add (hp u hu) (hq v hv))
    simp only [Term.weight,Term.times]
    omega

variable (t U : ℝ[X]) (s : TableEntries) (z : Chart)

theorem term_product (p q : Term) :
    (p.times q).apply t U s z = p.apply t U s z*q.apply t U s z := by
  simp only [Term.apply,Term.times,map_mul,pow_add]
  ring

theorem term_list (p : Term) (l : List Term) :
    sumTerms t U s z (l.map p.times) = p.apply t U s z * sumTerms t U s z l := by
  induction l with
  | nil => simp [sumTerms]
  | cons a l ih =>
    simp only [sumTerms,List.map_cons,List.sum_cons,term_product,mul_add] at *
    rw [ih]

theorem list_product (v w : List Term) :
    sumTerms t U s z (v.flatMap fun a => w.map a.times) =
      sumTerms t U s z v*sumTerms t U s z w := by
  induction v with
  | nil => simp [sumTerms]
  | cons a l ih =>
    have h := term_list t U s z a w
    simp only [sumTerms,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,add_mul] at *
    rw [ih,h]

theorem Formula.expanded (p : Formula) :
    sumTerms t U s z p.terms = p.apply t U s z := by
  induction p with
  | scalar d => simp [sumTerms,terms,Term.apply,apply]
  | quart => simp [sumTerms,terms,Term.apply,apply]
  | lin => simp [sumTerms,terms,Term.apply,apply]
  | sum p q hp hq =>
    simp only [sumTerms,terms,List.map_append,List.sum_append,apply] at *
    rw [hp,hq]
  | product p q hp hq =>
    rw [terms,list_product,hp,hq,apply]

end
end StructureCompetition.Marks45
