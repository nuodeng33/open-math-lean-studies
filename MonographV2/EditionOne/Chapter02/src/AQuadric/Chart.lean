module

public import AQuadric.System

/-! A-QUADRIC-INFINITY. Chart elimination at a nonzero u-coordinate for the two cleared derivative equations. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) {u w l : 𝕜}

def wChart (u l : 𝕜) := d.conic l/(2*u)
def psi (u l : 𝕜) := d.potential u (d.wChart u l) l

def ru (u l : 𝕜) :=
  d.du u (d.wChart u l) l - d.dw u (d.wChart u l) l * d.wChart u l/u
def rl (u l : 𝕜) :=
  d.dl u (d.wChart u l) l - d.dw u (d.wChart u l) l * d.normal l/(2*u)
def fx (u l : 𝕜) := u^4*d.ru u l
def fy (u l : 𝕜) := 2*u^3*d.rl u l
def multiplier (u l : 𝕜) := -d.dw u (d.wChart u l) l/(2*u)

lemma chart_iff (hu : u ≠ 0) : d.constraint u w l = 0 ↔ w = d.wChart u l := by
  rw [constraint,sub_eq_zero,wChart,eq_div_iff (mul_ne_zero (by norm_num) hu),
    mul_comm w]

lemma unique_g (hu : u ≠ 0) (g : 𝕜) :
    d.Gw ⟨u,d.wChart u l,l,g⟩ = 0 ↔ g = d.multiplier u l := by
  simp only [Gw,multiplier]
  rw [eq_div_iff (mul_ne_zero (by norm_num) hu),eq_neg_iff_add_eq_zero]
  constructor <;> intro h <;> linear_combination h

lemma chart_gu (hu : u ≠ 0) :
    d.Gu ⟨u,d.wChart u l,l,d.multiplier u l⟩ = d.ru u l := by
  simp only [Gu,multiplier,ru]
  field_simp
  ring

lemma chart_gl (hu : u ≠ 0) :
    d.Gl ⟨u,d.wChart u l,l,d.multiplier u l⟩ = d.rl u l := by
  simp only [Gl,multiplier,rl]
  field_simp
  ring

theorem chart_system (hk : d.κ ≠ 0) (hu : u ≠ 0) (g : 𝕜) :
    d.system ⟨u,w,l,g⟩ ↔
      w = d.wChart u l ∧ g = d.multiplier u l ∧ d.fx u l = 0 ∧ d.fy u l = 0 := by
  rw [←d.high_system _ hk,d.high_iff _ hk,E0]
  dsimp only
  rw [d.chart_iff hu]
  constructor
  · rintro ⟨rfl,ha,hb,hc⟩
    have he := (d.unique_g hu g).mp hb
    rw [he,d.chart_gu hu] at ha
    rw [he,d.chart_gl hu] at hc
    exact ⟨rfl,he,by rw [fx,ha,mul_zero],by rw [fy,hc,mul_zero]⟩
  rintro ⟨rfl,rfl,ha,hb⟩
  refine ⟨rfl,d.chart_gu hu |>.trans ?_,(d.unique_g hu _).mpr rfl,d.chart_gl hu |>.trans ?_⟩
  · exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero 4 hu)
  exact (mul_eq_zero.mp hb).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu))

end Input

end
end MultiplicationBudget.AQuadric
