import TriangleScale

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

open Module

variable [FiniteDimensional ℝ E]

def Triangular (t : Tri E) (y : E) : Prop :=
  ∃ (z : Fin (finrank ℝ (Perp y)))
    (b : OrthonormalBasis (Option (Option {k // k ≠ z})) ℝ E),
      b none = y ∧ coords t b = triangle _

theorem atPeak {t : Tri E} (ht : Symmetric t) (b : OrthonormalBasis I ℝ E)
    (h : graph (coords t b)=0) {y : E} (hy : Top t y) :
    4 ≤ energy (coords t b) ∧ (energy (coords t b)=4 → Triangular t y) := by
  obtain ⟨c,a,hc,hv⟩ := sliceBasis t ht hy.1
  rw [energyBasis t b c]
  exact applyChart ht hy c a hc hv (zeroOtherBasis t b c h)

theorem quarter {t : Tri E} (ht : Symmetric t) (b : OrthonormalBasis I ℝ E)
    (h : graph (coords t b)=0) (x : E) (hx : ‖x‖=1) :
    4*(t x x x)^2 ≤ energy (coords t b) := by
  by_cases hn : t x x x=0
  · rw [hn]
    simpa using energyNN t b
  obtain ⟨y,hy,hm,htop⟩ := maximize t b hx hn
  have he := (atPeak (scaleSymm ht _) b (vanishScale t b h _) htop).1
  rw [scaleEnergy,inv_pow,inv_mul_eq_div] at he
  have hh := (le_div_iff₀ (sq_pos_of_ne_zero hy)).mp he
  linarith

theorem nonzero {t : Tri E} (ht : Symmetric t) (b : OrthonormalBasis I ℝ E)
    (x : E) (hx : ‖x‖=1) (hcost : energy (coords t b)<4*(t x x x)^2) :
    graph (coords t b) ≠ 0 := fun h => hcost.not_ge (quarter ht b h x hx)

theorem classify {t : Tri E} (ht : Symmetric t) (b : OrthonormalBasis I ℝ E)
    {x : E} (hx : ‖x‖=1) (hn : t x x x ≠ 0) :
    (graph (coords t b)=0 ∧ 4*(t x x x)^2 = energy (coords t b)) ↔
      Triangular ((t x x x)⁻¹ • t) x := by
  constructor
  · rintro ⟨h,he⟩
    have hh := topIf hx hn (fun z hz => by linarith [quarter ht b h z hz])
    apply (atPeak (scaleSymm ht _) b (vanishScale t b h _) hh).2
    rw [scaleEnergy,←he]
    field_simp
  · rintro ⟨z,c,_,hc⟩
    have hz := zeroOtherBasis ((t x x x)⁻¹ • t) c b (by rw [hc,triangleZero])
    have he := energyBasis ((t x x x)⁻¹ • t) b c
    rw [hc,triangleNorm,scaleEnergy,inv_pow,inv_mul_eq_div] at he
    constructor
    · funext i
      have h := congrFun hz i
      rw [scaleGraph,Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hn))
    · exact ((div_eq_iff (pow_ne_zero 2 hn)).mp he).symm

end TriangleReturn
