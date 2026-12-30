import KSFinalHlLimit

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {R : ι→Ask a} {I : Finset ι} {k i : Key a} {b s : Bool}

theorem pin_one (h : Forces R I 1 (Single k b)) : Pin R I k b :=
  ⟨h.weaken (cap_one k) (fun _ _ ht => ht),
   h.weaken le_rfl (fun _ _ ht => ne_of_eq_of_ne ht (different b))⟩

theorem Pin.parent (hp : Up i k) (h : Pin R I k b) : Safe R I i (!b) := by
  apply h.1.weaken (linked hp).1
  intro t ht hh
  rw [away,Bool.not_not]
  exact edge_sign (ht.2 i k hp) hh

theorem Marked.left (h : Marked R I i k b) : Forces R I 1 (away i b) :=
  Forces.weaken h le_rfl (fun _ ht he => (marked_sign (ht.1 i) (ht.1 k) he).1)

theorem Marked.safe (h : Marked R I i k b) (hp : Up i k) : Safe R I i b :=
  h.left.weaken (linked hp).2.2 (fun _ _ hs => hs)

theorem Marked.upgrade (h : Marked R I i k b) (hp : Up i k)
    (g : Safe R I k (!b)) : Pin R I i b := by
  refine ⟨(Forces.pair h g).weaken (linked hp).2.1 ?_,h.left⟩
  intro t ht hh
  obtain ⟨he,h0⟩ := hh
  rw [away,Bool.not_not] at h0
  have h1 := (marked_sign (ht.1 i) (ht.1 k) he).2
  have hz := (guarded (ht.1 k) h1).resolve_right h0
  rwa [Link,hz,add_zero] at he

theorem Marked.agree (hl : Local R I) (h : Marked R I i k b) (g : Marked R I i k s) : b=s := by
  obtain ⟨_,_,e,f⟩ := (Forces.pair h g).satisfy hl (by omega)
  exact color_inj b s ((show _=multiplier b from e).symm.trans f)

theorem Marked.no_reverse (hl : Local R I) (h : Marked R I i k b) : ¬Pin R I k (!b) := by
  intro g
  obtain ⟨_,ht,hh,he⟩ := (Forces.pair h g.1).satisfy hl (by have := (cap_join k).2;omega)
  exact (marked_sign (ht.1 i) (ht.1 k) hh).2 he

theorem Pin.choose (hl : Local R I) (h : Pin R I k b) : Allow R I k (multiplier b) := by
  refine ⟨(color_abs b).le,?_,?_⟩
  · intro s hs
    obtain ⟨t,_,he,hg⟩ := (h.1.pair hs.2).satisfy hl (cap_join k).2
    rw [Single] at he
    have hn : multiplier b≠multiplier (!s) := ne_of_eq_of_ne he.symm hg
    cases b <;> cases s <;> simp [multiplier] at hn ⊢
  intro s hs
  obtain ⟨_,_,he,hg⟩ := (h.1.pair hs).satisfy hl (cap_join k).1
  exact ne_of_eq_of_ne (Eq.symm he) hg

end Helly
end
end KSFinal
