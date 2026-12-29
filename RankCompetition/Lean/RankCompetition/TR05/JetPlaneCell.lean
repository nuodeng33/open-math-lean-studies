module

public import RankCompetition.TR05.JetPlaneBasic

/-!
The two rows in an active rectangle and in each of its two exterior strips.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

namespace Coordinates
variable (G : Coordinates A B I) [Fintype I] (v : I → Point A B) (w : I → Bool → ℝ)

def inside (k : Bool) (a : A) (b : B) :=
  ∑ i, cell (G.center i) (v i) (G.coeff i k) (w i k) a b

def vacantX (a : A) := ∀ i, a ≠ G.x i
def vacantY (b : B) := ∀ i, b ≠ G.y i

theorem split_inside (k : Bool) (a : A) (b : B) :
    G.inside v w k a b =
      (∑ i, w i k * Twin.spike (G.x i) a * Twin.spike (G.y i) b) +
      (∑ i, G.coeff i k * (v i).1 a * Twin.spike (G.y i) b) +
      ∑ i, G.coeff i k * (v i).2 b * Twin.spike (G.x i) a := by
  rw [inside,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [cell,value,change,center]
  ring

theorem blank (k : Bool) {a : A} {b : B} (ha : G.vacantX a) (hb : G.vacantY b) :
    G.inside v w k a b = 0 := by
  rw [split_inside]
  simp [Twin.spike_away (ha _),Twin.spike_away (hb _)]

theorem strip_x (k : Bool) (i : I) {b : B} (hb : G.vacantY b) :
    G.inside v w k (G.x i) b = G.coeff i k * (v i).2 b := by
  rw [split_inside]
  simp only [Twin.spike_away (hb _),mul_zero,sum_const_zero,zero_add]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro j _ he
  rw [Twin.spike_away (G.x.injective.ne he.symm),mul_zero]

theorem strip_y (k : Bool) {a : A} (j : I) (ha : G.vacantX a) :
    G.inside v w k a (G.y j) = G.coeff j k * (v j).1 a := by
  rw [split_inside]
  simp only [Twin.spike_away (ha _),mul_zero,zero_mul,sum_const_zero,zero_add,add_zero]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp
  intro i _ he
  rw [Twin.spike_away (G.y.injective.ne he.symm),mul_zero]

theorem core (k : Bool) (i j : I) :
    G.inside v w k (G.x i) (G.y j) =
      w i k * Twin.spike (G.y i) (G.y j) +
      G.coeff j k * (v j).1 (G.x i) + G.coeff i k * (v i).2 (G.y j) := by
  rw [split_inside]
  simp [Twin.spike,mul_ite]
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h]

end Coordinates

end Plane

end RankCompetition.TR05.Jet
