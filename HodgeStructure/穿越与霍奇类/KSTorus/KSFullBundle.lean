import KSFullTransgression

namespace KSTorus
open KSClifford KSFull KSEnergy
open scoped Matrix
noncomputable section

structure ConnectionFamily (L : T C → Type*) [∀ x, Fintype (L x)] (Cnn A E V : Type*)
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Cnn → ∀ x, L x → M ℝ
  skew : ∀ c x i, (field c x i)ᵀ = -field c x i
  continuous : ∀ c i j k l, Continuous (fun x => curv (field c) x i j k l)
  transgress : ∀ a b, homologous (curv (field a)) (curv (field b))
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


namespace ConnectionFamily
variable {L : T C → Type*} [∀ x, Fintype (L x)] {Cnn A E V : Type*}
    [Ring A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : ConnectionFamily L Cnn A E V) {s : ℚ} {c : Cnn}

theorem same (t : represents (curv (G.field c)) (s:ℝ)) (a : Cnn) :
    represents (curv (G.field a)) (s:ℝ) :=
  changeConnection t (G.continuous a) (G.transgress a c)

def gauge (t : represents (curv (G.field c)) (s:ℝ)) :
    Gauge (haar C) L (s:ℝ) Cnn A E V where
  field := G.field
  skew := G.skew
  periods a := coefficients (G.same t a)
  bar := G.bar
  symbol := G.symbol
  square := G.square
  multiplication := G.multiplication
  action := G.action
  neutral := G.neutral
  conjugate := G.conjugate
  evaluation := G.evaluation
  separates := G.separates
  residual := G.residual
  contract := G.contract

end ConnectionFamily
end
end KSTorus
