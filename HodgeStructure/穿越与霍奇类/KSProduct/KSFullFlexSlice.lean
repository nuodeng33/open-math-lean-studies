import KSFullFlexAxis

namespace KSFlex
open CategoryTheory Opposite Filter Topology KSOctet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPatch (D W)
open KSProjection (Domain)
open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open scoped Classical
variable (b : Bool) {Ω Ψ : Opened} {O L : Domain}

def point (y : W) (x : slice b y Ω) : Ω :=
  ⟨insert b x.val (KSOuter.Atlas.project y),x.property⟩

theorem allowed (y : W) (f : functions Ω) :
    KSInvariant.analytic (fun x : slice b y Ω => f.val (point b y x)) := by
  intro w h
  have t (z : W) (m : KSOuter.Atlas.project z ∈ slice b y Ω) :
      project (insert b z y) ∈ Ω := by rw [commutes]; exact m
  have a := f.property _ (t w h)
  have d := regularPin b y
  have e : ambient f.val ∘ (fun z => insert b z y) =ᶠ[𝓝 w]
      KSInvariant.through (fun x : slice b y Ω => f.val (point b y x)) := by
    filter_upwards [(slice b y Ω).isOpen.preimage KSOuter.Atlas.projContinuous |>.mem_nhds h]
      with z m
    change KSOuter.Atlas.project z ∈ slice b y Ω at m
    rw [Function.comp_apply,atPoint _ (t z m),KSInvariant.through,dite_eq_left m]
    exact congrArg f.val (Subtype.ext (commutes b z y))
  exact ⟨(a.1.comp w ((d.of_le (by simp)).restrict_scalars ℝ).contDiffAt).congr_of_eventuallyEq e.symm,
    (a.2.comp w (d.differentiable (by simp) w)).congr_of_eventuallyEq e.symm⟩

def along (y : W) (Ω : Opened) :
    functions Ω →+* KSInvariant.functions (slice b y Ω) where
  toFun f := ⟨fun x => f.val (point b y x),allowed b y f⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

theorem alongRes (y : W) (h : Ω ≤ Ψ) (f : functions Ψ) :
    along b y Ω (cut h f) = KSInvariant.cut (thin b h y) (along b y Ψ f) := rfl

def fromSide (O : Domain) : KSInvariant.functions O →+* functions (around b O) :=
  (includeAt b (around b O)).comp (KSInvariant.cut (contains b O))

theorem vary (h : O ≤ L) (f : KSInvariant.functions L) :
    fromSide b O (KSInvariant.cut h f) = cut (bigger b h) (fromSide b L f) := rfl

end
end KSFlex