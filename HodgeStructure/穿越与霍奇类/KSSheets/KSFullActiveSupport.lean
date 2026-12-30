import KSFullActiveVanishing

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open Filter Topology

theorem finiteTest (a : V → Set J) (x : V → J → ℂ)
    (p : V) (t : V → Prop) (f : (a p).Finite)
    (h : ∀ᶠ z in 𝓝 (0:V), ∀ j, j ∈ a (z+p) ↔ j ∈ a p ∧ t z) :
    (∀ j ∈ a p, ∀ᶠ z in 𝓝 0, t z → x z j=0) ↔
      ∀ᶠ z in 𝓝 0, ∀ j ∈ a (z+p), x z j=0 := by
  rw [←eventually_all_finite f]
  constructor
  · intro d
    filter_upwards [d,h] with z r u j k
    exact r j ((u j).mp k).1 ((u j).mp k).2
  intro d
  filter_upwards [d,h] with z r u j k l
  exact r j ((u j).mpr ⟨k,l⟩)

theorem oneCheck (p : V) (b : Bool) {x : V → Period → ℂ} (q : uniform x) :
    (∀ m ∈ labels p b, ideal (current b) (proj m (mk q))) ↔
    ∀ᶠ z in 𝓝 0, ∀ m ∈ labels (z+p) b, x z m=0 := by
  rw [←finiteTest (fun y => labels y b) x p (KSReframe.normal b)
    (labelsFinite p b) (singleSet p b)]
  exact forall_congr' fun m => forall_congr' fun _ => onOne _ (q.one m)

theorem jointCheck (p : V) {x : V → Γ → ℂ} (q : uniform x) :
    (∀ m ∈ both p, KSKoszul.combined KSGerm.f KSGerm.g (proj m (mk q))) ↔
    ∀ᶠ z in 𝓝 0, ∀ m ∈ both (z+p), x z m=0 := by
  rw [←finiteTest both x p KSDeck.plane (bothFinite p) (doubleSet p)]
  exact forall_congr' fun m => forall_congr' fun _ => onBoth (q.one m)

end
end KSActive