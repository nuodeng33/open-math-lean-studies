module

public import SignBudget.GlobalSeven
public import SignBudget.CornerSeven
public import SignBudget.LeadingSeven
public import SignBudget.UpperSeven
public import SignBudget.Main

@[expose] public section

/-!
# The leading constant at four products

A real minimizing point of the obstruction surface is compatible with
actual circuits after a width-dependent seventh Chebyshev correction.
The infimum in the program problem is never assumed attained.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

def radii : Set ℝ :=
  {s | ∃ a b c : ℝ, obstructionAt (C a * Z + remainder7 b c) = 0 ∧ s = |b|+|c|}

def beta := sInf radii

theorem sharp_of_corner {a b : ℝ} (ha : a ∈ Icc 0.2350996 0.2350998)
    (hb : b ∈ Icc 0.408400060469 0.408400060470)
    (hbase : ∀ y : ℝ, 0 ≤ -obstructionAt (C y * Z + remainder7 b 0))
    (hz : obstructionAt (C a * Z + remainder7 b 0) = 0)
    (hnear : ∀ᶠ t in 𝓝 b, t ≠ b → 0 < (t-b)*obstructionAt (C a*Z + remainder7 t 0)) :
    IsLeast radii b ∧ beta = b ∧
    Tendsto (fun h : ℝ => E 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 (429*b/131072)) := by
  have hpos : 0 < b := by linarith [hb.1]
  have hmin : IsLeast radii b := by
    refine ⟨⟨a,b,0,hz,by rw [abs_of_pos hpos,abs_zero,add_zero]⟩,?_⟩
    rintro _ ⟨u,v,w,he,rfl⟩
    exact global_seven hb hbase u v w he
  obtain ⟨u,_,hu⟩ := Endpoint.leading 4
  rw [Endpoint.order_four] at hu
  have he : Tendsto (fun h : ℝ => E 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 u) := by
    simpa only [show (7:ℝ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast] using hu
  have hl := leading_seven_lower b (global_seven hb hbase) u he
  have hh : u ≤ 429*b/131072 := by
    refine le_of_forall_gt_imp_ge_of_dense fun v hv => ?_
    exact le_of_tendsto he (seven_upper ha hb hnear hv)
  refine ⟨hmin,hmin.csInf_eq,?_⟩
  rw [le_antisymm hl hh]
  exact he

/-- The least radius is attained, and it determines the leading constant. -/
theorem sharp :
    IsLeast radii beta ∧ beta ∈ Icc 0.408400060469 0.408400060470 ∧
    Tendsto (fun h : ℝ => E 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 (429*beta/131072)) := by
  obtain ⟨a,b,ha,hb,hbase,hz,hnear⟩ := corner_seven
  obtain ⟨hm,he,ht⟩ := sharp_of_corner ha hb hbase hz hnear
  rw [he]
  exact ⟨hm,hb,ht⟩

end SignBudget.Four

namespace SignBudget.MF01
open Four

/-- The exact leading coefficient for the infimum of the genuine maxima. -/
theorem sharp_four :
    IsLeast radii beta ∧ beta ∈ Icc 0.408400060469 0.408400060470 ∧
    Tendsto (fun h : ℝ => optimal 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 (429*beta/131072)) := by
  obtain ⟨hm,hb,ht⟩ := Four.sharp
  refine ⟨hm,hb,ht.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  rw [optimal_eq _ (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)]

theorem leading_constant_range :
    429*beta/131072 ∈ Icc (0.00133669758561:ℝ) 0.00133669758562 := by
  obtain ⟨h₁,h₂⟩ := sharp_four.2.1
  constructor <;> linarith

end SignBudget.MF01
