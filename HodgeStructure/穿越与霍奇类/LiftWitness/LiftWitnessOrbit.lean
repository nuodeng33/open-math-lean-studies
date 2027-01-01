import LiftWitnessPowers

namespace LiftWitness

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

def Few {Z : Type*} [AddCommGroup Z] (f : Z →+ Z) (z : Z) :=
  (Set.range (seqAt f z)).Finite

theorem finite_steps (z : D) (hz : FiniteOrder z) : Few r.step z := by
  have he := low_torsion r _ hz
  obtain ⟨n,hn,hd⟩ := hz
  apply (Set.finite_range (fun i : Fin n => i.val • z)).subset
  rintro _ ⟨l,rfl⟩
  exact ⟨⟨2^l % n,Nat.mod_lt _ hn⟩, by
    rw [raw_iter _ _ 2 he]
    exact (nsmul_eq_mod_nsmul _ hd).symm⟩

theorem repeated {Z : Type*} [AddCommGroup Z] (f : Z →+ Z) (z : Z)
    (hz : Few f z) : ∃ a b : ℕ, a < b ∧ seqAt f z a = seqAt f z b := by
  let _ : Finite (Set.range (seqAt f z)) := hz
  obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨seqAt f z n,n,rfl⟩ : Set.range (seqAt f z)))
  have e : seqAt f z a = seqAt f z b := congrArg Subtype.val he
  exact (lt_or_gt_of_ne hn).elim (fun h => ⟨a,b,h,e⟩) (fun h => ⟨b,a,h,e.symm⟩)

end LiftWitness
