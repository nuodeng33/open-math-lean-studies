import KSFullActiveNearby

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V clip clipFree good mk rho limit comp)
open KSUnary (first second)
open Filter Topology

theorem onOne (b : Bool) {w : V → ℂ} (k : good w) :
    ideal (current b) (mk k) ↔ ∀ᶠ z in 𝓝 0, KSReframe.normal b z → w z = 0 := by
  let i := first b
  let j := second b
  let u := (clip i).comp (clip j)
  have r : rho i j (mk k) = mk (comp k u) := rfl
  rw [current,KSGerm.ker _ _ (KSUnary.differs b),r,←KSGerm.mk_zero,KSGerm.equal]
  constructor
  · intro e
    filter_upwards [e] with z h t
    obtain ⟨a,c⟩ := (KSUnary.locus _ _).mp t
    change w (clip (first b) (clip (second b) z))=0 at h
    rwa [clipFree c,clipFree a] at h
  intro e
  filter_upwards [(limit u).eventually e] with z h
  exact h ((KSUnary.locus _ _).mpr (KSPatch.zeroCoords _ _ (Ne.symm (KSUnary.differs b)) z))

theorem onBoth {w : V → ℂ} (k : good w) :
    KSKoszul.combined KSGerm.f KSGerm.g (mk k) ↔ ∀ᶠ z in 𝓝 0, KSDeck.plane z → w z=0 := by
  rw [←KSGerm.support.kernel,KSGerm.localNormal,←KSGerm.mk_zero,KSGerm.equal]
  constructor
  · intro e
    filter_upwards [e] with z h t
    obtain ⟨a,b,c,d⟩ := t
    change w (clip 0 (clip 1 (clip 2 (clip 3 z))))=0 at h
    rwa [clipFree d,clipFree c,clipFree b,clipFree a] at h
  intro e
  filter_upwards [(limit KSGerm.spectators).eventually e] with z h
  obtain ⟨a,b,c,d⟩ := KSPatch.allFour z
  exact h ⟨c,d,a,b⟩

end
end KSActive