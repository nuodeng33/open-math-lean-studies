import KSFinalAdBound

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {C : G→ℝ→Prop} {ι : Type} {x : ι→G} {b : ι→ℝ}

def lower (C : G→ℝ→Prop) (p : G →+ ℝ) := ∀ y c,C y c → p y ≤ c

def funded (C : G→ℝ→Prop) (x : ι→G) (b : ι→ℝ) :=
  ∃ p : G →+ ℝ, lower C p ∧ ∀ i, b i≤p (x i)

def sound (C : G→ℝ→Prop) (x : ι→G) (b : ι→ℝ) :=
  ∀ I : Multiset ι, ∀ c, C (requests x I) c → returns b I≤c

theorem affordable (h : funded C x b) : sound C x b := by
  obtain ⟨p,hp,hm⟩ := h
  intro I c hc
  apply le_trans _ (hp _ _ hc)
  clear hc
  induction I using Multiset.induction_on with
  | empty => simp [requests,returns]
  | @cons i I ih =>
    rw [← Multiset.singleton_add,requests_add,returns_add,map_add]
    exact add_le_add (by simpa [requests,returns] using hm i) ih

/-- The same additive price supports every requested value if and
    only if every finite batch, with repetitions, passes comparison. -/
theorem certificate (h : System C) : funded C x b ↔ sound C x b := by
  refine ⟨affordable,?_⟩
  intro hf
  have safe (r : ℝ) (hr : ((0:G),r)∈record C x b) : r≤0 := by
    obtain ⟨I,y,c,hc,he⟩ := hr
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have hy : requests x I=y := sub_eq_zero.mp h1.symm
    rw [h2]
    exact sub_nonpos.mpr (hf I c (hy.symm ▸ hc))
  obtain ⟨p,hp⟩ := (additive_iff (h.free x b) (h.join x b) (h.cover x b)).mpr safe
  refine ⟨p,?_,?_⟩
  · intro y c hc
    have he := hp (-y) (-c)
      (show (-y,-c)∈record C x b from ⟨0,y,c,hc,by simp [requests,returns]⟩)
    rwa [map_neg,neg_le_neg_iff] at he
  intro i
  exact hp (x i) (b i) ⟨{i},0,0,h.empty,by simp [requests,returns]⟩

end AdditiveCost
end
end KSFinal
