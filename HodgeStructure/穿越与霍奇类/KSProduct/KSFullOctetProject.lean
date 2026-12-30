import KSFullOctetSheaf

namespace KSOctet
open Filter Topology KSPatch KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {Ω Ψ : Opened}

def proj (b : Bool) (x : Points) := if b then x.2 else x.1
def row (b : Bool) : Coordinates →L[ℂ] W :=
  if b then ContinuousLinearMap.snd ℂ W W else ContinuousLinearMap.fst ℂ W W

theorem prop (b : Bool) (x : Coordinates) :
    proj b (project x) = Atlas.project (row b x) := by
  cases b <;> rfl

theorem openMap (b : Bool) : IsOpenMap (proj b) := by
  cases b
  · exact isOpenMap_fst
  exact isOpenMap_snd

def side (b : Bool) (Ω : Opened) : KSProjection.Domain :=
  ⟨proj b '' (Ω : Set Points),openMap b _ Ω.isOpen⟩

theorem upper (b : Bool) (h : Ω ≤ Ψ) : side b Ω ≤ side b Ψ :=
  Set.image_mono h

def projectTo (b : Bool) (x : Ω) : side b Ω :=
  ⟨proj b x.val,⟨x.val,x.property,rfl⟩⟩

theorem lifted (b : Bool) (f : KSInvariant.functions (side b Ω)) :
    regular (fun x : Ω => f.val (projectTo b x)) := by
  intro x t
  have u (y : Coordinates) (p : project y ∈ Ω) : Atlas.project (row b y) ∈ side b Ω :=
    ⟨project y,p,prop b y⟩
  have a := f.property _ (u x t)
  apply replace (f:=KSInvariant.through f.val ∘ row b)
    ⟨a.1.comp x ((row b).restrictScalars ℝ).contDiff.contDiffAt,
      a.2.comp x ((row b).differentiableAt)⟩
  filter_upwards [near t] with y s
  rw [atPoint _ s,Function.comp_apply,KSInvariant.through,dite_eq_left (u y s)]
  exact congrArg f.val (Subtype.ext (prop b y).symm)

def includeAt (b : Bool) (Ω : Opened) : KSInvariant.functions (side b Ω) →+* functions Ω where
  toFun f := ⟨fun x => f.val (projectTo b x),lifted b f⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

theorem natural (b : Bool) (h : Ω ≤ Ψ) (f : KSInvariant.functions (side b Ψ)) :
    cut h (includeAt b Ψ f)=includeAt b Ω (KSInvariant.cut (upper b h) f) := rfl

end
end KSOctet