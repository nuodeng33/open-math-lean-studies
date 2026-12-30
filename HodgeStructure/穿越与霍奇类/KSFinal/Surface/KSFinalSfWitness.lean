import KSFinalSfGreedy

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def Witness (f : Value a) := ∃ S n t,
  Build a S n ∧ signal a S=f ∧ Test t ∧ Aligned f t ∧ (n:ℤ)≤score t f

variable {k i : Key a} {f : Value a} {b : Bool}

theorem origin (a : ℕ) : Witness (0:Value a) := by
  refine ⟨0,0,0,.nil,signal_zero _,?_,?_,?_⟩
  · simp [Test]
  · intro i b h
    cases b <;> simp [multiplier] at h
  simp [score_zero]

theorem split_one (hz : tip f k) (hk : favors b (f k))
    (hp : ¬∃ i, Up i k ∧ favors b (f i)) (h : Witness (reduce f k b)) :
    Witness f := by
  obtain ⟨S,n,t,hS,he,ht,ha,hh⟩ := h
  have haa := reduce_align hk ha
  have hd : clear t k b := fun i hi hn => hp ⟨i,hi,haa i b hn⟩
  obtain ⟨s,hs,hsf,hsn⟩ := can_extend ht haa hz hk hd
  refine ⟨_,_,_,hS.add (simple k b),?_,hs,hsf,?_⟩
  · rw [signal_add,unit_read,he,reduce_restore]
  omega

theorem split_two (hz : tip f k) (hk : favors b (f k)) (hp : Up i k) (hi : favors b (f i))
    (h : Witness (reduce (reduce f k b) i b)) : Witness f := by
  obtain ⟨S,n,t,hS,he,ht,ha,hh⟩ := h
  have hi' : favors b (reduce f k b i) := by rwa [reduce_other f hp.ne.symm]
  have haa := reduce_align hk (reduce_align hi' ha)
  obtain ⟨s,hs,hsf,hsn⟩ := can_pair ht haa hz hk hp hi
  obtain ⟨T,_,hT,hf⟩ := fuse hp b
  refine ⟨_,_,_,hS.add hT,?_,hs,hsf,?_⟩
  · rw [signal_add,hf,he,← add_assoc,reduce_restore,reduce_restore]
  omega

theorem deepest (h : f≠0) : ∃ k b, tip f k ∧ favors b (f k) := by
  classical
  let s := Finset.univ.filter fun i => f i≠0
  have hn : s.Nonempty := by
    by_contra hh
    apply h
    funext i
    exact Classical.byContradiction fun hi => hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨k,hk,hu⟩ := Finset.exists_max_image s (fun i => i.1.val) hn
  have ht : tip f k := by
    intro j hj
    exact Classical.byContradiction fun hn' => (not_le.mpr hj.strict)
      (hu j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hn'⟩))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hk).2 with h|h
  · exact ⟨k,true,ht,h⟩
  exact ⟨k,false,ht,h⟩

end Surface
end
end KSFinal
