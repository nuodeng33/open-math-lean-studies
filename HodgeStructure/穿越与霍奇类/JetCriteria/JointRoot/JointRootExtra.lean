import JointRootLift

namespace JointRoot

variable {R ι : Type*} [CommRing R] {I : ι → Ideal R} {p : ι → R}

def Fits (I : ι → Ideal R) (p : ι → R) (P : R) : Prop :=
  ∀ i, p i - P ∈ I i

theorem agrees (I : ι → Ideal R) (p : ι → R) {P : R} (h : Fits I p P) :
    Compatible I p := by
  intro i j _
  rw [← sub_sub_sub_cancel_right (p i) (p j) P]
  exact (I i ⊔ I j).sub_mem (Ideal.mem_sup_left (h i)) (Ideal.mem_sup_right (h j))

theorem preserve {P z : R} (h : Fits I p P) (hz : ∀ i, z ∈ I i) :
    Fits I p (P+z) := by
  intro i
  rw [← sub_sub]
  exact (I i).sub_mem (h i) (hz i)

theorem withExtra [Fintype ι] (h : PairwiseOnly I)
    (K : Ideal R) (hk : ∀ i, K ⊔ I i = ⊤) (t : R) :
    (∃ P : R, Fits I p P ∧ t - P ∈ K) ↔ Compatible I p := by
  constructor
  · rintro ⟨_, hP, _⟩
    exact agrees _ _ hP
  · intro hp
    obtain ⟨P, hP⟩ := glue h hp Finset.univ
    obtain ⟨a, ha, b, hb, e⟩ := many K Finset.univ (I := I) fun i _ => hk i
    refine ⟨P+(t-P)*b,
      preserve (fun i => hP i (Finset.mem_univ i)) (fun i =>
        (I i).mul_mem_left _ (hb i (Finset.mem_univ i))), ?_⟩
    have ee : t-(P+(t-P)*b) = (t-P)*a := by
      calc
        _ = (t-P)*(a+b) - (t-P)*b := by rw [e]; ring
        _ = _ := by ring
    rw [ee]
    exact K.mul_mem_left _ ha

end JointRoot
