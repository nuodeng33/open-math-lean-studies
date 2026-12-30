import KSFullCrossGridActual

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

def insert {A : Type} (b : Bool) (x y : A) : A × A :=
  if b then (y,x) else (x,y)

theorem back (x y : D) : proj b (insert b x y)=x := by cases b <;> rfl

theorem other (x y : D) : proj (!b) (insert b x y)=y := by cases b <;> rfl

theorem continuousPin (y : D) : Continuous (fun x => insert b x y) := by
  cases b
  · exact continuous_id.prodMk continuous_const
  exact continuous_const.prodMk continuous_id

theorem regularPin (y : W) : ContDiff ℂ ω (fun x => insert b x y) := by
  cases b
  · exact contDiff_id.prodMk contDiff_const
  exact contDiff_const.prodMk contDiff_id

theorem commutes (x y : W) :
    project (insert b x y)=insert b (KSOuter.Atlas.project x) (KSOuter.Atlas.project y) := by
  cases b <;> rfl

def around (O : Domain) : Opened :=
  ⟨proj b ⁻¹' (O : Set D),O.isOpen.preimage (by cases b; exact continuous_fst; exact continuous_snd)⟩

def slice (y : W) (Ω : Opened) : Domain :=
  ⟨(fun x => insert b x (KSOuter.Atlas.project y)) ⁻¹' (Ω : Set Points),
    Ω.isOpen.preimage (continuousPin b _)⟩

theorem bigger (h : O ≤ L) : around b O ≤ around b L := fun _ e => h e
theorem thin (h : Ω ≤ Ψ) (y : W) : slice b y Ω ≤ slice b y Ψ := fun _ e => h e

theorem contains (O : Domain) : side b (around b O) ≤ O := by
  rintro _ ⟨x,t,rfl⟩
  exact t

end
end KSFlex