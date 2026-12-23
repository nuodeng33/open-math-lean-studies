module

public import StructureCompetition.Physical45.SignedScale

/-! NIL-PHYSICAL-44. The actual 39-slot target has the claimed two-sided limit. All ten cubic coefficients are freely prescribed. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter
open scoped Polynomial
noncomputable section

def nil (w : Cubic) : Active := fun i =>
  if h : slot i % 4 = 3 ∧ slot i / 4 < 10 then w ⟨slot i / 4,h.2⟩ else 0

lemma active_sub (a b c τ : ℝ) (p q : ℝ[X]) :
    active a b c τ (p-q) = active a b c τ p - active a b c τ q := by
  ext i
  simp [active,sub_div]

namespace Center
variable (y : Center) {P : Ambient} {r : ℝ}

def limiting (P : Ambient) : Cubic := fun i => 4*y.direction P i / y.direction P 9

def lifted (P : Ambient) (r : ℝ) : Active := fun i => y.weight P r (slot i)

theorem lifted_eq (hp : y.direction P 9 ≠ 0) (hr : r ≠ 0) (hl : lead P r ≠ 0) :
    active y.a y.b y.c (y.scale P r) (y.normalize P r) = y.lifted P r := by
  have eq : active y.a y.b y.c (y.scale P r) (y.normalize P r-y.origin) = y.lifted P r :=
    funext (fun i => y.weight_eq hp hr hl (slot i))
  rwa [active_sub,y.active_origin,sub_zero] at eq

theorem lifted_continuous (hp : y.direction P 9 ≠ 0) :
    ContinuousAt (fun z : Data => y.lifted z.1 z.2) (P,0) :=
  continuousAt_pi.mpr fun i => y.weight_continuous hp (slot i)

theorem lifted_zero (P : Ambient) : y.lifted P 0 = nil (y.limiting P) := by
  ext i
  have h := slot_bounds i
  rw [lifted,weight,y.scale_zero,nil]
  split
  next he =>
    rw [he.1,Nat.sub_self,pow_zero,mul_one,y.change_zero]
    simp only [limiting,direction,proj]
    rw [show 4*(slot i/4)+3 = slot i by omega]
  next he =>
    rw [zero_pow (by omega : 3-slot i%4 ≠ 0),mul_zero]

theorem limiting_top (hp : y.direction P 9 ≠ 0) : y.limiting P 9 = 4 := by
  rw [limiting,mul_div_cancel_right₀ _ hp]

theorem limiting_put {w : Cubic} (hw : w 9 = 4) {u : ℝ} (hu : u ≠ 0) :
    y.direction (y.put (u • w)) 9 ≠ 0 ∧ y.limiting (y.put (u • w)) = w := by
  simp only [right_inverse,Pi.smul_apply,smul_eq_mul,hw]
  refine ⟨mul_ne_zero hu (by norm_num),?_⟩
  ext i
  simp only [limiting,right_inverse,Pi.smul_apply,smul_eq_mul,hw]
  field_simp

end Center

end
end StructureCompetition.Physical45
