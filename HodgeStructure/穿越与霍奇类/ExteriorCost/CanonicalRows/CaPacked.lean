import CaUnits

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

def packed (s : Finset ι) (t : ℕ) (l : List V) :=
  slots s ((List.replicate t D.pt ++ l.map D.odd) ++ List.replicate t (1 : ι → A))

theorem point_power (s : Finset ι) (t : ℕ) (l : List V) :
    slots s (List.replicate t D.pt ++ l.map D.odd) =
        points D s ^ t * letters D s l := by
  induction t with
  | zero => simp [letters]
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,pow_succ',mul_assoc,← ih]
    symm
    apply slots_point
    · intro a ha
      rcases List.mem_append.mp ha with ht|hv
      · rw [(List.mem_replicate.mp ht).2]
        exact D.central
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
        exact fun i j => D.even i v j
    · intro a ha
      rcases List.mem_append.mp ha with ht|hv
      · rw [(List.mem_replicate.mp ht).2]
        exact D.square
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
        exact fun i => D.top i v

theorem packed_slots (s : Finset ι) (t : ℕ) (l : List V)
    (h : s.card = l.length + 2*t) :
    packed D s t l = t.factorial • (points D s ^ t * letters D s l) := by
  unfold packed
  rw [slots_tail,point_power]
  simp only [List.length_append,List.length_replicate,List.length_map]
  omega

end CanonicalRows
