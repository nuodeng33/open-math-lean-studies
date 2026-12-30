import KSFullPiecesTransposed

namespace KSIsolate
open CategoryTheory Opposite Filter Topology KSProjection KSPieces
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPresent (staysOut)
open scoped Classical
variable {I : Type} {H : Set V} {C : I → Set V} {k : Fin 6} {p : V}

open KSNative (Native)
open KSBundle (Bundle sections geometric)
open KSInvariant (functions)
open scoped KSRestrict KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {Ω : Domain} {H' : Set V}

def mask (H : Set V) (g : above k Ω → W) (z : above k Ω) :=
  if z.val ∈ H then g z else 0

variable (e : Pieces H C) (i : I) {g : above k Ω → W}

include e in
theorem part (v : Native H G k Ω g) : Native (C i) G k Ω (mask (C i) g) := by
  constructor
  · intro z h
    exact ite_eq_right h
  · intro a z
    change (if shift a z.val ∈ C i then g (deck a z) else 0)=
      G a z.val (if z.val ∈ C i then g z else 0)
    by_cases h : z.val ∈ C i
    · rw [ite_eq_left ((e.action i a z.val).mpr h),ite_eq_left h,v.deckLaw]
    rw [ite_eq_right (mt (e.action i a z.val).mp h),ite_eq_right h,map_zero]
  intro x h
  obtain ⟨r,t,w⟩ := v.regular x h
  refine ⟨r,t,?_⟩
  filter_upwards [w] with y a b d
  exact (ite_eq_left d).trans (a b (included e i d))

include e in
theorem extend (v : Native (C i) G k Ω g) : Native H G k Ω g := by
  refine ⟨fun z t => v.vanishes z (fun x => t (included e i x)),v.deckLaw,?_⟩
  intro x h
  by_cases t : x ∈ C i
  · obtain ⟨r,u,a⟩ := v.regular x h
    refine ⟨r,u,?_⟩
    filter_upwards [a,e.localize i x t] with y b q l m
    exact b l (q.mpr m)
  refine ⟨fun _ => 0,Eventually.of_forall (fun _ => KSRegular.FiniteAt.constant _),?_⟩
  filter_upwards [separate e i x t] with y b l _
  exact v.vanishes ⟨y,l⟩ b

end
end KSIsolate