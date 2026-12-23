module

public import StructureCompetition.Transition45.TargetNormal

/-! Local data for a guarded family. A regular branch, a discriminant branch and a fold use different visibility rules. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y] {p : P} {x : X}
    {F : P × X → Y} {G : Set (P × X)} {U : Set X}
    {b : I → P → X} {V : P → I → Prop} {R : P → Prop}

def validFiber (U : Set X) (F : P × X → Y) (G : Set (P × X)) (q : P) :=
  {a | a ∈ U ∧ (q,a) ∈ G ∧ F (q,a) = 0}

structure Packet (F : P × X → Y) (G : Set (P × X)) (p : P) (x : X)
    (b : I → P → X) (V : P → I → Prop) (R : P → Prop) : Prop where
  through : ∀ i, b i p = x
  cont : ∀ i, ContinuousAt (b i) p
  sound : ∀ᶠ q in 𝓝 p, ∀ i, V q i → (q,b i q) ∈ G ∧ F (q,b i q) = 0
  unique : ∀ᶠ q in 𝓝 p, ∀ i j, V q i → V q j → b i q = b j q → i = j
  analytic : ∀ᶠ q in 𝓝 p, ∀ i, V q i → AnalyticAt ℝ (b i) q
  complete : ∀ᶠ z in 𝓝 (p,x), R z.1 → z ∈ G → F z = 0 → ∃ i, V z.1 i ∧ b i z.1 = z.2

structure Local (F : P × X → Y) (G : Set (P × X)) (p : P) (U : Set X)
    (b : I → P → X) (V : P → I → Prop) (R : P → Prop) : Prop where
  sound : ∀ᶠ q in 𝓝 p, ∀ i, V q i → b i q ∈ validFiber U F G q
  unique : ∀ᶠ q in 𝓝 p, ∀ i j, V q i → V q j → b i q = b j q → i = j
  analytic : ∀ᶠ q in 𝓝 p, ∀ i, V q i → AnalyticAt ℝ (b i) q
  complete : ∀ᶠ q in 𝓝 p, R q → ∀ a ∈ validFiber U F G q, ∃ i, V q i ∧ b i q = a

theorem Packet.localize [Finite I] (h : Packet F G p x b V R) (hU : U ∈ 𝓝 x) :
    ∃ D ⊆ U, IsOpen D ∧ x ∈ D ∧ Local F G p D b V R := by
  have all := h.complete
  rw [nhds_prod_eq] at all
  obtain ⟨Q,hQ,D,hD,sub⟩ := mem_prod_iff.mp all
  let A := interior (D ∩ U)
  have openA : IsOpen A := isOpen_interior
  have center : x ∈ A := mem_interior_iff_mem_nhds.mpr (inter_mem hD hU)
  have near : ∀ᶠ q in 𝓝 p, ∀ i, b i q ∈ A := by
    refine eventually_all.mpr fun i => (h.cont i).eventually ?_
    rw [h.through]
    exact openA.mem_nhds center
  refine ⟨A,fun _ ha => (interior_subset ha).2,openA,center,?_,h.unique,h.analytic,?_⟩
  · filter_upwards [h.sound,near] with q ok here
    exact fun i hi => ⟨here i,ok i hi⟩
  filter_upwards [hQ] with q hq
  intro hR a ha
  exact sub (show (q,a) ∈ Q ×ˢ D from ⟨hq,(interior_subset ha.1).1⟩) hR ha.2.1 ha.2.2

end
end StructureCompetition.Transition45
