import KSFinalSfFork

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def unit (i : Key a) (b : Bool) : Value a := fun k => multiplier b * delta i k

theorem unit_self (i : Key a) (b : Bool) : unit i b i=multiplier b := by
  simp [unit,delta]

theorem unit_other {i j : Key a} (h : i≠j) (b : Bool) : unit i b j=0 := by
  simp [unit,delta,h]

theorem unit_read (i : Key a) (b : Bool) : signal a (gate i b)=unit i b :=
  funext fun k => gate_flux k i b

theorem unit_score (t : Value a) (i : Key a) (b : Bool) :
    score t (unit i b)=t i*multiplier b := by
  rw [score,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),unit_self]
  intro j _ h
  rw [unit_other h.symm,mul_zero]

/-- Two adjacent equal-sign gates give one admissible surface word
    by deleting the shared pair and one self-dual pair. -/
theorem fuse {i k : Key a} (h : Up i k) (b : Bool) :
    ∃ S : Word, S.card=4 ∧ Build a S 1 ∧ signal a S=unit i b+unit k b := by
  obtain ⟨x,hx,he⟩ := h.sibling b
  let S := fork k b+atom x+atom (point i (!b))
  have hw : S+pair (point k b)+pair half=gate i b+gate k b := by
    rw [gate_eq,gate_eq,he]
    simp only [S,pair,opposite,point]
    ac_rfl
  have hm : Makes a S := by
    apply Makes.cancel (point k b)
    apply Makes.cancel half
    rw [hw]
    exact .add (simple i b).makes (simple k b).makes
  refine ⟨S,by simp [S,fork_size,atom],.face ?_ ?_ (made_signs hm),?_⟩
  · exact join_live (join_live (fork_live k b) (atom_live hx)) (atom_live (point_live i _))
  · simp [S,fork_size,atom]
  have hs := congrArg (signal a) hw
  rwa [signal_add a (gate i b) (gate k b),signal_add,signal_add,signal_pair,signal_pair,add_zero,add_zero,
    unit_read,unit_read] at hs

end Surface
end
end KSFinal
