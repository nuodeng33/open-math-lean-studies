import KSFullTriangular

namespace KSFull
open KSClifford KSEnergy MeasureTheory
open scoped Matrix
noncomputable section

/-- Four times the real and imaginary parts of the exterior square
projection to (0,2), in covector conventions. -/
def antiPart (J R : M ℝ) : M ℝ × M ℝ :=
   (R - turn J R, J*R + R*Jᵀ)

theorem antiPartZero {J : M ℝ} (h : J*J = -1) (R : M ℝ) :
    antiPart J R = 0 ↔ turn J R = R := by
  constructor
  · intro e
    exact (sub_eq_zero.mp (congrArg Prod.fst e : R-turn J R = 0)).symm
  intro e
  have z := congrArg (fun S : M ℝ => J * S) e
  change J * (J * R * Jᵀ) = J * R at z
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h,neg_mul,one_mul,neg_mul] at z
  rw [antiPart,e,sub_self,←z,neg_add_cancel]
  rfl

/-- A family of unitary connections on a fixed bundle. The coordinate
index may vary with the point. A is an operator ring containing the
Dolbeault operators. On their squares, reading the zeroth-order
curvature coefficients loses no information. -/
structure Gauge {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (L : X → Type*) [∀ x, Fintype (L x)] (s : ℝ) (Cnn A E V : Type*)
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Cnn → ∀ x, L x → M ℝ
  skew : ∀ c x i, (field c x i)ᵀ = -field c x i
  periods : ∀ c, recorded μ (fun x => uSquare (field c x)) (proportional s)
  bar : Cnn → M ℝ → A
  symbol : A →+ (∀ x, L x → M ℝ × M ℝ)
  square : ∀ c J, J*J = -1 → ∀ x i,
      symbol (bar c J * bar c J) x i = antiPart J (field c x i)
  multiplication : ∀ c J, J*J = -1 →
      symbol (bar c J * bar c J) = 0 → bar c J * bar c J = 0
  action : Cnn → M ℝ → E → Cnn
  neutral : ∀ c J, action c J 0 = c
  conjugate : ∀ c J, J*J = -1 → ∀ u, ∃ a : Aˣ,
      bar (action c J u) J = (a : A) * bar c J * (a⁻¹ : Aˣ)
  evaluation : V →ₗ[ℝ] (∀ x, L x → ℝ)
  separates : Function.Injective evaluation
  residual : Cnn → M ℝ → V
  contract : ∀ c B x i, evaluation (residual c B) x i = (B * field c x i).trace

namespace Gauge

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {s : ℝ} {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Gauge μ L s Cnn A E V)

def pure (c : Cnn) (J : M ℝ) := ∀ x i, turn J (G.field c x i) = G.field c x i

def YM (c : Cnn) (p q a : VR) :=
  ∀ x, hyper ((fibre ℝ).rotation p q) ((fibre ℝ).invPlane a) (G.field c x)

theorem squareZero (c : Cnn) (J : M ℝ) (h : J*J = -1) :
    G.bar c J * G.bar c J = 0 ↔ G.pure c J := by
  constructor
  · intro z x i
    have e := G.square c J h x i
    rw [z,map_zero] at e
    exact (antiPartZero h _).mp e.symm
  intro w
  apply G.multiplication _ _ h
  funext x i
  exact (G.square _ _ h _ _).trans ((antiPartZero h _).mpr (w x i))

theorem invariantType (c : Cnn) (J : M ℝ) (h : J*J = -1) (u : E)
    (hc : G.pure c J) : G.pure (G.action c J u) J := by
  rw [←G.squareZero _ _ h] at hc ⊢
  obtain ⟨r,e⟩ := G.conjugate c J h u
  rw [e,mul_assoc,←mul_assoc (↑(r⁻¹) : A),←mul_assoc (↑(r⁻¹) : A),
     Units.inv_mul,one_mul,mul_assoc _ (G.bar c J),←mul_assoc (G.bar c J),hc,zero_mul,mul_zero]

theorem contraction (c : Cnn) (B : M ℝ) :
    G.residual c B = 0 ↔ ∀ x i, (B * G.field c x i).trace = 0 := by
  constructor
  · intro e x i
    rw [←G.contract,e,map_zero]
    rfl
  intro e
  apply G.separates
  rw [map_zero]
  funext x i
  exact (G.contract _ _ _ _).trans (e x i)

theorem splitYM (c : Cnn) (p q a : VR) :
    G.YM c p q a ↔ G.pure c ((fibre ℝ).rotation p q) ∧
      G.residual c ((fibre ℝ).invPlane a) = 0 := by
  rw [G.contraction]
  exact ⟨fun h => ⟨fun x i => (h x i).1,fun x i => (h x i).2⟩,
    fun h x i => ⟨h.1 x i,h.2 x i⟩⟩

theorem reset {c : Cnn} {p q a b : VR} (u : E) (f : (fibre ℝ).frame p q a)
    (hc : G.YM c p q a)
    (hz : G.residual (G.action c ((fibre ℝ).rotation p q) u) ((fibre ℝ).invPlane b) = 0) :
    G.YM (G.action c ((fibre ℝ).rotation p q) u) p q b :=
  (G.splitYM _ _ _ _).mpr ⟨G.invariantType _ _ ((fibre ℝ).matched f).complex _
    ((G.splitYM _ _ _ _).mp hc).1,hz⟩

end Gauge
end
end KSFull
