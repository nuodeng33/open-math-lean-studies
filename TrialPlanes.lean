module

public import TrialPairs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

namespace Planes

theorem v_coordinates_unit (a b c d : ℝ) (h : a*a+b*b+c*c+d*d=1) :
    (WithLp.toLp ((2 : ℕ) : ENNReal) ![a,b,c,d] : Ambient 4) ∈
      (Metric.sphere (0 : Ambient 4) 1 : Set (Ambient 4)) := by
    change (WithLp.toLp 2 ![a,b,c,d] : Ambient 4) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere,dist_zero_right]
    have hs := real_inner_self_eq_norm_sq (WithLp.toLp 2 ![a,b,c,d] : Ambient 4)
    rw [Algebraic.euclidean_product] at hs
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hs
    change a*a+(b*b+(c*c+d*d)) = ‖(WithLp.toLp 2 ![a,b,c,d]:Ambient 4)‖^2 at hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a,b,c,d]:Ambient 4)]
def v (a b c d : ℝ) (h : a*a+b*b+c*c+d*d=1) : Dir (Ambient 4) :=
  ⟨WithLp.toLp ((2 : ℕ) : ENNReal) ![a,b,c,d], v_coordinates_unit a b c d h⟩

@[simp] theorem z0 (a b c d h) : (v a b c d h:Ambient 4) 0 = a := rfl
@[simp] theorem z1 (a b c d h) : (v a b c d h:Ambient 4) 1 = b := rfl
@[simp] theorem z2 (a b c d h) : (v a b c d h:Ambient 4) 2 = c := rfl
@[simp] theorem z3 (a b c d h) : (v a b c d h:Ambient 4) 3 = d := rfl

theorem dot4 (a b c d x y z t h k) : ⟪(v a b c d h:Ambient 4),(v x y z t k:Ambient 4)⟫ =
    a*x+(b*y+(c*z+d*t)) := by
  rw [Algebraic.euclidean_product]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

def a1 := v (3/5) (4/5) 0 0 (by norm_num)
def a2 := v (3/5) (-4/5) 0 0 (by norm_num)
def a3 := v 0 0 (3/5) (4/5) (by norm_num)
def a4 := v 0 0 (3/5) (-4/5) (by norm_num)
def a5 := v 1 0 0 0 (by norm_num)
def a6 := v 0 0 1 0 (by norm_num)
def w := v (3*r/10) (4*r/10) (3*r/10) (4*r/10) (by nlinarith [r2])
def w' := v (3*r/10) (-4*r/10) (3*r/10) (-4*r/10) (by nlinarith [r2])
def A : Dict (Ambient 4) 6 := ![a1,a2,a3,a4,a5,a6]
def cmp : Dict (Ambient 4) 6 := ![a1,a2,a3,a4,w,w']
def target : Dict (Ambient 4) 2 := ![w,w']
variable {W : Dict (Ambient 4) 6}

set_option maxHeartbeats 700000 in
theorem coh : ∀ i j, i ≠ j → |⟪(A i:Ambient 4),(A j:Ambient 4)⟫| ≤ 3/5 := by
  norm_num [Fin.forall_fin_succ,A,a1,a2,a3,a4,a5,a6,dot4]

theorem exact_recovery (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law innerPair A) W) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ i, W (τ i) = A i := by
  have hi : Function.Injective A := gram_injective (show (3:ℝ)/5 < 1 by norm_num)
    (fun i j hij => (le_abs_self _).trans (coh i j hij))
  apply exact innerPair A W hl (by linarith) hi _ hu
  intro s _
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · have e : joint innerPair A 0 = (6/5:ℝ) • (a5:Ambient 4) := by
      change (a1:Ambient 4) + (a2:Ambient 4) = _
      ext i
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
        norm_num [a1,a2,a5]
    exact ⟨4,by rw [e,ray (by norm_num : (0:ℝ)<6/5)]; rfl⟩
  have e : joint innerPair A 1 = (6/5:ℝ) • (a6:Ambient 4) := by
    change (a3:Ambient 4) + (a4:Ambient 4) = _
    ext i
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num [a3,a4,a6]
  exact ⟨5,by rw [e,ray (by norm_num : (0:ℝ)<6/5)]; rfl⟩

end Planes
end Trials
end Dictionary
