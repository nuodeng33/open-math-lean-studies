import ParityForce

/-! The exact simultaneous logistic step in the blown-up coordinates. The
    chamber extension is only used after checking the strict activation mask. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Finset
attribute [local irreducible] pattern live

variable {α σ d s : ℝ} {m : Choice} {w : W}

theorem projected (m : Choice) (σ d : ℝ) (U : Hidden) :
    ∑ i ∈ pattern m, forceTerm σ d U i * g U i =
      baseSum m (fun i => g U i) - σ*d*nonlinear m σ d U := by
  rw [baseSum,nonlinear,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [forceTerm,show decay (label i*(σ*d*g U i)) =
    1/2 - label i*(σ*d*g U i)*bend (label i*(σ*d*g U i)) by rw [bend_eq];ring]
  linear_combination -weight eps i*σ*d*(g U i)^2*bend (label i*(σ*d*g U i)) * label_sq i

theorem trained (hα : 0 < α)
    (hm : live L (u (state σ α d s w)) = pattern m)
    (i : Site) (hi : i ∈ pattern m) :
    Mixed.residual eps (state σ α d s w) i * label i =
      forceTerm σ d (axis (α^4) d s w) i := by
  have h : 0 < g (u (state σ α d s w)) i := mem_live.mp (hm.symm ▸ hi)
  have h' : f (state σ α d s w) (x i) = σ*d*g (axis (α^4) d s w) i := by
    simp only [f,Fin.sum_univ_one,term]
    change σ*α*d * max (g (u (state σ α d s w)) i) 0 = _
    rw [max_eq_left h.le,actual_gate]
    field_simp
  rw [Mixed.residual,h',forceTerm,decay,div_eq_mul_inv,one_div]

theorem update_hidden (hα : 0 < α)
    (hm : live L (u (state σ α d s w)) = pattern m) :
    u (update L eps (α^2) (state σ α d s w)) = α⁻¹ • (axis (α^4) d s w +
      (α^4*d*σ) • force m σ d (axis (α^4) d s w)) := by
  let S := state σ α d s w
  let U := axis (α^4) d s w
  let f := fun i : Site => Mixed.residual eps S i * label i
  have he (i : Site) (hi : i ∈ pattern m) : f i = forceTerm σ d U i := trained hα hm i hi
  change ( (u S).1 + α^2 * a S * ∑ i ∈ live L (u S),f i,
    (u S).2.1 + α^2*a S*∑ i ∈ live L (u S), f i*(p i:ℝ),
    (u S).2.2 + α^2*a S*∑ i ∈ live L (u S), f i*(c i:ℝ)) = _
  change live L (u S) = pattern m at hm
  rw [hm,sum_congr rfl he,sum_congr rfl (fun i hi => congrArg (· * (p i:ℝ)) (he i hi)),
    sum_congr rfl (fun i hi => congrArg (· * (c i:ℝ)) (he i hi))]
  rw [show u S = α⁻¹ • U from rfl, show a S = σ*α*d from rfl]
  rw [smul_add,smul_smul,show α⁻¹*(α^4*d*σ) = α^2*(σ*α*d) by field_simp]
  rfl

theorem update_output (hα : 0 < α) (hs : 0 < s) (hσ : σ^2 = 1)
    (hm : live L (u (state σ α d s w)) = pattern m) :
    a (update L eps (α^2) (state σ α d s w)) =
      -σ*α*(d*multiplier m σ (α^4) d s w) := by
  let S := state σ α d s w
  let U := axis (α^4) d s w
  change σ*α*d + α^2 * ∑ i ∈ live L (u S),
    Mixed.residual eps S i * label i * g (u S) i = _
  have hh : (∑ i ∈ live L (u S),Mixed.residual eps S i * label i * g (u S) i) =
     α⁻¹ * (∑ i ∈ pattern m, forceTerm σ d U i * g U i) := by
    rw [show live L (u S) = pattern m from hm,mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold S U
    rw [trained hα hm i hi,actual_gate];ring
  rw [hh,projected,← mul_assoc (α^2),show α^2*α⁻¹=α by field_simp]
  unfold U
  rw [base_axis m hs,multiplier]
  linear_combination -α^5*d*baseSum m (fun i => g (T w) i)*hσ

abbrev Phase := ℝ × ℝ × ℝ × W
def factor (m : Choice) (σ : ℝ) (r : Phase) :=
  multiplier m σ r.1 r.2.1 r.2.2.1 r.2.2.2
def vfield (m : Choice) (σ : ℝ) (r : Phase) :=
  force m σ r.2.1 (axis r.1 r.2.1 r.2.2.1 r.2.2.2)
def move (m : Choice) (σ : ℝ) (r : Phase) : Phase :=
   (r.1,r.2.1*factor m σ r,r.2.2.1+r.1*r.2.1*σ*longitudinal (vfield m σ r),
     (factor m σ r)⁻¹ • (r.2.2.2 + σ • lateral (vfield m σ r)))
def lift (α σ : ℝ) (r : Phase) := state σ α r.2.1 r.2.2.1 r.2.2.2

theorem chart_update (hα : 0 < α) (hσ : σ^2 = 1) {r : Phase}
    (hb : r.1 = α^4) (hs : 0 < r.2.2.1)
    (hm : live L (u (lift α σ r)) = pattern m) (hq : 0 < factor m σ r) :
    update L eps (α^2) (lift α σ r) = lift α (-σ) (move m σ r) := by
  rcases r with ⟨b,d,s,w⟩
  change b = α^4 at hb
  subst b
  let q := multiplier m σ (α^4) d s w
  let v := force m σ d (axis (α^4) d s w)
  change update L eps (α^2) (state σ α d s w) = state (-σ) α (d*q)
    (s+α^4*d*σ*longitudinal v) (q⁻¹ • (w+σ • lateral v))
  ext1 j
  rw [Subsingleton.elim j 0]
  apply Prod.ext
  · exact update_output hα hs hσ hm
  · change u _ = α⁻¹ • axis (α^4) (d*q) (s+α^4*d*σ*longitudinal v)
      (q⁻¹ • (w+σ • lateral v))
    rw [axis_update _ _ _ _ _ _ (show q ≠ 0 from hq.ne')]
    exact update_hidden hα hm

end MAIS.CoinLine.Parity.Original
