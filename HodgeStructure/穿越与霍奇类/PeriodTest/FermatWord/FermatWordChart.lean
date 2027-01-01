import FermatWordPeak

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype J]

def ray (V : I → J → ℤ) (y : J → ℝ) (i : I) : ℝ := dot (V i) y

def origin (c : I → ℚ) : I → ℝ := fun i => (c i : ℝ)

def chart (V : I → J → ℤ) (c : I → ℚ) (y : J → ℝ) : I → ℝ :=
  origin c + ray V y

theorem ray_add (V : I → J → ℤ) (y z : J → ℝ) :
    ray V (y+z) = ray V y + ray V z := by
  funext i
  exact dot_add _ _ _

theorem ray_scale (V : I → J → ℤ) (t : ℝ) (y : J → ℝ) :
    ray V (t • y) = t • ray V y := by
  funext i
  exact dot_scale _ _ _

theorem chart_cont (V : I → J → ℤ) (c : I → ℚ) : Continuous (chart V c) := by
  apply continuous_pi
  intro i
  simp only [chart,Pi.add_apply,ray,dot]
  fun_prop

theorem drop_grid (h : J → ℤ) (y : J → ℝ) (b : ℝ) :
    Int.fract (b + dot h y) = Int.fract (b + dot h (fun j => Int.fract (y j))) := by
  let m : ℤ := ∑ j, h j * ⌊y j⌋
  have eqn : dot h (fun j => Int.fract (y j)) = dot h y - (m:ℝ) := by
    simp only [dot,Int.fract,m,mul_sub,Int.cast_sum,Int.cast_mul,Finset.sum_sub_distrib]
  rw [eqn, ← add_sub_assoc,Int.fract_sub_intCast]

variable [Fintype I]

theorem cover (V : I → J → ℤ) (c : I → ℚ) (y : J → ℝ)
    (ρ : ℝ) (hρ : ρ < 1) :
    ∃ S : Finset (J → ℝ), ∀ z : J → ℝ, ∃ t ∈ S,
     ρ < peak (chart V c y) (chart V c z + ray V t) := by
  let U (t : J → ℝ) := {z | ρ < peak (chart V c y) (chart V c z + ray V t)}
  have ho (t : J → ℝ) : IsOpen (U t) :=
    isOpen_lt continuous_const ((peak_cont _).comp ((chart_cont V c).add continuous_const))
  have ha : Set.Icc (0 : J → ℝ) 1 ⊆ ⋃ t, U t := by
    intro z _
    apply Set.mem_iUnion.mpr
    refine ⟨y-z, ?_⟩
    change ρ < peak _ _
    rw [show chart V c z + ray V (y-z) = chart V c y from by
      simp only [chart,add_assoc,← ray_add,add_sub_cancel]]
    rwa [peak_self]
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U ho ha
  refine ⟨S,fun z => ?_⟩
  have hn : (fun j => Int.fract (z j)) ∈ Set.Icc (0 : J → ℝ) 1 :=
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨t,ht,hval⟩ := Set.mem_iUnion₂.mp (hS hn)
  refine ⟨t,ht, ?_⟩
  have hxy (i : I) : Int.fract ((chart V c z + ray V t) i) =
      Int.fract ((chart V c (fun j => Int.fract (z j)) + ray V t) i) := by
    simp only [chart, Pi.add_apply, add_right_comm _ _ (ray V t i)]
    exact drop_grid (V i) z _
  rw [peak_congr _ hxy]
  exact hval

end
end FermatWord
