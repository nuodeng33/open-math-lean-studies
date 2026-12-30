import KSFullSpecializeFinite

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

/-- Actual changes of the covering coordinate, with both directions
regular on the whole vector space. -/
structure Axes where
  f : V → V
  g : V → V
  forward : ContDiff ℂ ω f
  reverse : ContDiff ℂ ω g
  fg : ∀ x, f (g x)=x
  gf : ∀ x, g (f x)=x

def fixed : Axes :=
  ⟨id,id,contDiff_id,contDiff_id,fun _ => rfl,fun _ => rfl⟩

def across (s t : Fin 6) : Axes :=
  ⟨KSSingle.move s t,KSSingle.move t s,KSSingle.moveRegular _ _,KSSingle.moveRegular _ _,
    fun x => KSTranslate.round x t s,fun x => KSTranslate.round x s t⟩

variable (q : Axes) (p : V)

def localAt (z : V) := q.g (z+q.f p)
def center (z : V) := q.f z - q.f p

theorem read (z : V) : q.f (localAt q p z)=z+q.f p := q.fg _

theorem undo (z : V) : center q p (localAt q p z)=z := by rw [center,read,add_sub_cancel_right]

theorem restore (z : V) : localAt q p (center q p z)=z := by
  rw [localAt,center,sub_add_cancel,q.gf]

theorem atOrigin : localAt q p 0=p := by rw [localAt,zero_add,q.gf]

theorem away : ContDiff ℂ ω (localAt q p) :=
  q.reverse.comp (contDiff_id.add contDiff_const)

theorem back : ContDiff ℂ ω (center q p) :=
  q.forward.sub contDiff_const

theorem toPoint : Tendsto (localAt q p) (𝓝 0) (𝓝 p) := by
  have h := ((away q p).continuous.continuousAt (x:=0)).tendsto
  rwa [atOrigin] at h

theorem toOrigin : Tendsto (center q p) (𝓝 p) (𝓝 0) := by
  have h := ((back q p).continuous.continuousAt (x:=p)).tendsto
  simpa only [show center q p p=0 by rw [center,sub_self]] using h

end
end KSLocale