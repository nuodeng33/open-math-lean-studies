import KSFinalHlChildren

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {R : ι→Ask a} {I : Finset ι} {k i : Key a} {b s : Bool} {x y : ℤ}

theorem lift_marked (hl : Local R I) (hp : Up i k) (h : Marked R I i k b)
    (hx : Allow R I i x) : ∃ y, Allow R I k y ∧ Match R I i k x y := by
  obtain ⟨y,hy,he⟩ : ∃ y, Allow R I k y ∧ x+y=multiplier b := by
    rcases guarded hx.1 (hx.2.2 b (h.safe hp)) with h0|h1
    · subst x
      exact ⟨_,give_child hl hp h hx,zero_add _⟩
    subst x
    exact ⟨0,give_parent hl hp h hx,add_zero _⟩
  refine ⟨y,hy,by rw [he,color_abs],?_⟩
  intro s hs
  rw [he,h.agree hl hs]

theorem lift_test (hl : Local R I) (hp : Up i k) (hx : Allow R I i x) :
    ∃ y, Allow R I k y ∧ Match R I i k x y := by
  by_cases hm : ∃ b, Marked R I i k b
  · obtain ⟨b,hb⟩ := hm
    exact lift_marked hl hp hb hx
  obtain ⟨y,hy,he⟩ := default_value hl k
  refine ⟨y,hy,?_,fun b hb => (hm ⟨b,hb⟩).elim⟩
  rcases he with rfl|⟨b,hb,rfl⟩
  · rw [add_zero]
    exact hx.1
  have hn := hx.2.2 (!b) (hb.parent hp)
  rw [Bool.not_not] at hn
  exact color_fit _ _ hx.1 hn

def Prefix (R : ι→Ask a) (I : Finset ι) (t : Value a) (n : ℕ) :=
  ∀ k : Key a, k.1.val<n →
    Allow R I k (t k) ∧ ∀ i, Up i k → Match R I i k (t i) (t k)

theorem can_pick (hl : Local R I) {t : Value a} {n : ℕ} (ht : Prefix R I t n) (k : Key a) :
    ∃ y, k.1.val=n → Allow R I k y ∧ ∀ i, Up i k → Match R I i k (t i) y := by
  by_cases hk : k.1.val=n
  · by_cases hp : ∃ i, Up i k
    · obtain ⟨i,hi⟩ := hp
      have he : i.1.val<n := hi.strict.trans_eq hk
      obtain ⟨y,hy,hm⟩ := lift_test hl hi (ht i he).1
      refine ⟨y,fun _ => ⟨hy,?_⟩⟩
      intro j hj
      rwa [hj.unique hi]
    obtain ⟨y,hy,_⟩ := default_value hl k
    exact ⟨y,fun _ => ⟨hy,fun i hi => (hp ⟨i,hi⟩).elim⟩⟩
  exact ⟨0,fun h => (hk h).elim⟩

end Helly
end
end KSFinal
