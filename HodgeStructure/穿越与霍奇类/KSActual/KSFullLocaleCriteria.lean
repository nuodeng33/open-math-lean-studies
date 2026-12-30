import KSFullLocaleTransfer

namespace KSLocale
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (both labels)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type}

variable (q : Axes) (p : V)
theorem single [FiniteDimensional ℂ M] (b : Bool) {x : V → Period → Box M}
    (h : existsAt p x)
    (w : ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.onePlain b M (q.f z) j (x z j)=0)
    (t : ∀ᶠ z in 𝓝 p, ∀ j ∈ labels (q.f z) b, x z j 3=0) :
    ∃ y, existsAt p y ∧ ∀ᶠ z in 𝓝 p, ∀ j,
      KSDeflate.onePlain b M (q.f z) j (y z j)=x z j := by
  apply crossing q p (r:=KSDeflate.onePlain b M)
  have e : ∀ᶠ z in 𝓝 0, ∀ j,
      KSDeflate.onePlain b M (z+q.f p) j (x (localAt q p z) j)=0 := by
    filter_upwards [(toPoint q p).eventually w] with z g
    rwa [read] at g
  apply (KSSpecialize.complete (q.f p) b (inward q p h) e).mpr
  filter_upwards [(toPoint q p).eventually t] with z g
  rwa [read] at g

theorem pair {x : V → Γ → Both ℂ} (h : existsAt p x)
    (w : ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.doublePlain (q.f z) j (x z j)=0)
    (t : ∀ᶠ z in 𝓝 p, ∀ j ∈ both (q.f z), x z j 3 3=0) :
    ∃ y, existsAt p y ∧ ∀ᶠ z in 𝓝 p, ∀ j, KSDeflate.doublePlain (q.f z) j (y z j)=x z j := by
  apply crossing q p (r:=KSDeflate.doublePlain)
  have e : ∀ᶠ z in 𝓝 0, ∀ j,
      KSDeflate.doublePlain (z+q.f p) j (x (localAt q p z) j)=0 := by
    filter_upwards [(toPoint q p).eventually w] with z g
    rwa [read] at g
  apply (KSSpecialize.pairCriterion (q.f p) (inward q p h) e).mpr
  filter_upwards [(toPoint q p).eventually t] with z g
  rwa [read] at g

end
end KSLocale