module

public import RankCompetition.NR01.TransferScaleDirection
public import RankCompetition.NR01.TransferScaleSystem
public import RankCompetition.NR01.TransferScaleRepair

/-! Different labels may have different known directions.
After one orientation choice per label all remaining
constraints are linear in the unknown profiles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {X : Fin r → Term n}

theorem mixed (hn : 0 < n) (h : Gives X) (ha : ∀ l, Over n (X l).u ∨ Over n (X l).v) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y := by
  let H := fun l => Over n (X l).u
  let A := fun p : Fin n × Fin n => fun l => if H l then (X l).u p.1 else (X l).v p.2
  let b := fun p : Fin n × Fin n => 2*cos (theta n)*slack n p.1 p.2
  let f := fun p : Fin n × Fin n => fun l => (l,if H l then p.2 else p.1)
  let x := fun q : Fin r × Fin n => if H q.1 then (X q.1).v q.2 else (X q.1).u q.2
  have hA (p l) : RationalAt n (A p l) := by
    by_cases hh : H l
    · rw [show A p l = (X l).u p.1 by simp [A,hh]]
      exact hh _
    rw [show A p l = (X l).v p.2 by simp [A,hh]]
    exact (ha l).resolve_left hh _
  have hb (p) : RationalAt n (b p) := ⟨_,entry hn 1 p.1 p.2⟩
  have hx (q) : 0 ≤ x q := by
    unfold x
    split
    · exact (X _).vn _
    exact (X _).un _
  have he (p) : ∑ l, A p l*x (f p l) = b p := by
    refine (sum_congr rfl fun l _ => ?_).trans (h p.1 p.2)
    by_cases hh : H l <;> simp [A,f,x,hh,Term.val,mul_comm]
  obtain ⟨y,hy,hg⟩ := system hn A b f hA hb x hx he
  let u := fun l i => if H l then (X l).u i else y (l,i)
  let v := fun l j => if H l then y (l,j) else (X l).v j
  have hu (l i) : 0 ≤ u l i ∧ (u l i = 0 ↔ (X l).u i = 0) ∧ RationalAt n (u l i) := by
    by_cases hh : H l
    · simp only [u,ite_eq_left hh]
      exact ⟨(X l).un _,trivial,hh _⟩
    obtain ⟨hr,hp,ht⟩ := hy (l,i)
    simp only [x,ite_eq_right hh] at ht
    simp only [u,ite_eq_right hh]
    exact ⟨hp,ht,hr⟩
  have hv (l j) : 0 ≤ v l j ∧ (v l j = 0 ↔ (X l).v j = 0) ∧ RationalAt n (v l j) := by
    by_cases hh : H l
    · obtain ⟨hr,hp,ht⟩ := hy (l,j)
      simp only [x,ite_eq_left hh] at ht
      simp only [v,ite_eq_left hh]
      exact ⟨hp,ht,hr⟩
    simp only [v,ite_eq_right hh]
    exact ⟨(X l).vn _,trivial,(ha l).resolve_left hh _⟩
  let Y := fun l => (⟨u l,v l,fun i => (hu l i).1,fun j => (hv l j).1⟩ : Term n)
  refine ⟨Y,?_,fun l => ⟨fun i => (hu l i).2.1,fun j => (hv l j).2.1⟩,
    fun l => ⟨fun i => (hu l i).2.2,fun j => (hv l j).2.2⟩⟩
  intro i j
  refine (sum_congr rfl fun l _ => ?_).trans (hg (i,j))
  by_cases hh : H l <;> simp [A,f,Y,u,v,hh,Term.val,mul_comm]

end RankCompetition.NR01.Transfer.Scale
