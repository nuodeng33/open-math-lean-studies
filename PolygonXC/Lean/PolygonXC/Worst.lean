module

public import PolygonXC.LowerPolygonGeneric

/-! The worst-case function and its two-sided bound on the same class of inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open EuclideanGeometry
open scoped EuclideanGeometry
namespace PolygonExtensionComplexity

def costs (n : ℕ) : Set ℝ :=
  {z | ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) = z}

def worst (n : ℕ) := sSup (costs n)

theorem hull_bound {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤ 168 * Real.sqrt n + 6 := by
  obtain ⟨m,h,hm⟩ := planar_hull_formulation (show 0 < n by omega) p
  exact (Nat.cast_le.mpr (extensionComplexity_le h)).trans hm

theorem worst_bounds {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (8 * (n : ℝ)) - 3 ≤ worst n ∧ worst n ≤ 168 * Real.sqrt n + 6 := by
  have hb (z) (h : z ∈ costs n) : z ≤ 168 * Real.sqrt n + 6 := by
    obtain ⟨p,_,rfl⟩ := h
    exact hull_bound hn p
  obtain ⟨p,hp,he⟩ := PolygonXC.generic_polygon_xc_lower_exists n
  let x := extensionComplexity (convexHull ℝ (Set.range p))
  have hx : (x : ℝ) ∈ costs n := ⟨p,hp,rfl⟩
  refine ⟨?_,csSup_le ⟨_,hx⟩ hb⟩
  apply le_trans _ (le_csSup ⟨_,hb⟩ hx)
  rw [sub_le_iff_le_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast he⟩

theorem square_root_order {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt n ≤ worst n ∧ worst n ≤ 174 * Real.sqrt n := by
  obtain ⟨hl,hu⟩ := worst_bounds hn
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  refine ⟨le_trans ?_ hl,?_⟩
  · rw [le_sub_iff_add_le,Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [h,Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
      sq_nonneg (Real.sqrt (n:ℝ) - 2)]
  · linarith only [hu,hz]

end PolygonExtensionComplexity
