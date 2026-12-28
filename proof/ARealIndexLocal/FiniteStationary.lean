module

public import AQuadricTransfer.RealCount
public import AQuadric.Stationary

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic AQuadricTransfer
noncomputable section

def realPointMap (x : Point ℝ) : Point ℂ :=
  ⟨(x.u : ℂ),(x.w : ℂ),(x.l : ℂ),(x.g : ℂ)⟩

theorem realPointMap_injective : Function.Injective realPointMap := by
  intro x y he
  cases x
  cases y
  simp only [realPointMap, Point.mk.injEq, Complex.ofReal_inj] at he ⊢
  exact he

theorem realSystem_map (d : Input ℝ) (hk : d.κ ≠ 0) (x : Point ℝ) (hs : d.system x) :
    (mapInput (algebraMap ℝ ℂ) d).system (realPointMap x) := by
  let φ := algebraMap ℝ ℂ
  let e := mapInput φ d
  let y := realPointMap x
  have hk' : e.κ ≠ 0 := by change φ d.κ ≠ 0; exact (map_ne_zero φ).mpr hk
  obtain ⟨h0,hu,hw,hl⟩ := (d.high_iff x hk).mp ((d.high_system x hk).mpr hs)
  have he0 : e.E0 y = φ (d.E0 x) := by
    simp [e,y,φ,mapInput,realPointMap,Input.E0,Input.constraint,Input.conic,Input.middle,
      Input.offset,Input.T,Input.B,Input.M,Input.A]
  have heu : e.Gu y = φ (d.Gu x) := by
    simp [e,y,φ,mapInput,realPointMap,Input.Gu,Input.du,Input.q,Input.axis,
      Input.mixed,Input.D10,Input.T,Input.cULW,Input.cULL,Input.cUU,Input.cUW,Input.cUL,Input.rU]
  have hew : e.Gw y = φ (d.Gw x) := by
    simp [e,y,φ,mapInput,realPointMap,Input.Gw,Input.dw,Input.p,
      Input.mixed,Input.D10,Input.cULW,Input.cWLL,Input.cUW,Input.cWL,Input.rW]
  have hel : e.Gl y = φ (d.Gl x) := by
    simp [e,y,φ,mapInput,realPointMap,Input.Gl,Input.dl,Input.p,Input.q,
      Input.T,Input.cULW,Input.cULL,Input.cWLL,Input.cLLL,
      Input.cUL,Input.cWL,Input.cLL,Input.rL,Input.normal,Input.middle,Input.B]
  exact (e.high_system y hk').mp ((e.high_iff y hk').mpr ⟨by rw [he0,h0,map_zero],
    by rw [heu,hu,map_zero],by rw [hew,hw,map_zero],by rw [hel,hl,map_zero]⟩)

theorem finite_real_system (d : Input ℝ) (hop : specialize d actualFullOpen ≠ 0) :
    Finite {x : Point ℝ // d.system x} := by
  have hG := (actual_principal_conditions d _ hop).1
  have hc := real_complexified_count d hop
  let : Finite {x : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system x} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let f : {x : Point ℝ // d.system x} → {x : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system x} :=
    fun x => ⟨realPointMap x.val,realSystem_map d hG.k x.val x.property⟩
  exact Finite.of_injective f (fun a b he => Subtype.ext (realPointMap_injective (congrArg Subtype.val he)))

theorem finite_real_stationary (d : Input ℝ) (hop : specialize d actualFullOpen ≠ 0) :
    Finite {p : ℝ × ℝ × ℝ // d.stationary p.1 p.2.1 p.2.2} := by
  classical
  have hG := (actual_principal_conditions d _ hop).1
  let := finite_real_system d hop
  let f : {p : ℝ × ℝ × ℝ // d.stationary p.1 p.2.1 p.2.2} → {x : Point ℝ // d.system x} := fun p =>
    let h := ((d.stationary_iff hG.k hG.smooth).mp p.property).exists
    ⟨⟨p.val.1,p.val.2.1,p.val.2.2,h.choose⟩,(d.high_system _ hG.k).mp h.choose_spec⟩
  apply Finite.of_injective f
  intro a b he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun p => p.val.u) he
  apply Prod.ext
  · exact congrArg (fun p => p.val.w) he
  · exact congrArg (fun p => p.val.l) he
end
end MultiplicationBudget.ARealIndexLocal
