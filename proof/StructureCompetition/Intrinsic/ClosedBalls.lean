module

public import StructureCompetition.Intrinsic.Auxiliary

/-! Semialgebraic distance comparisons for the genuine Euclidean and product metrics. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection
noncomputable section

def Balls (E : Type*) [AddCommGroup E] [Module ℝ E] [MetricSpace E] :=
  Semi (fun z : (E × E) × ℝ => dist z.1.1 z.1.2 ≤ z.2)

variable {E F W : Type*} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
  [AddCommGroup F] [Module ℝ F] [MetricSpace F] [AddCommGroup W] [Module ℝ W]

lemma Balls.le (h : Balls E) {x y : W → E} {a : W → ℝ}
    (hx : PMap x) (hy : PMap y) (ha : IsPoly a) :
    Semi (fun w => dist (x w) (y w) ≤ a w) :=
  Semi.preimage h ((hx.prod hy).prod ha.as_map)

theorem Balls.prod (h : Balls E) (g : Balls F) : Balls (E × F) := by
  let A := ((E × F) × (E × F)) × ℝ
  have hx : PMap (fun w : A => w.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun w : A => w.1.2) := PMap.snd.comp PMap.fst
  have ha : IsPoly (fun w : A => w.2) := PMap.snd.scalar
  exact ((h.le (PMap.fst.comp hx) (PMap.fst.comp hy) ha).and
    (g.le (PMap.snd.comp hx) (PMap.snd.comp hy) ha)).congr
      fun _ => by rw [Prod.dist_eq,max_le_iff]

theorem balls_real : Balls ℝ := by
  have hx : IsPoly (fun w : (ℝ × ℝ) × ℝ => w.1.1) := (PMap.fst.comp PMap.fst).scalar
  have hy : IsPoly (fun w : (ℝ × ℝ) × ℝ => w.1.2) := (PMap.snd.comp PMap.fst).scalar
  have ha : IsPoly (fun w : (ℝ × ℝ) × ℝ => w.2) := PMap.snd.scalar
  have neg : IsPoly (fun w : (ℝ × ℝ) × ℝ => -w.2) := by
    simpa only [zero_sub] using (IsPoly.const 0).sub ha
  exact ((neg.le (hx.sub hy)).and ((hx.sub hy).le ha)).congr
    fun _ => by rw [Real.dist_eq,abs_le]

theorem balls_aux : ∀ n, Balls (AuxSpace n)
  | 0 => ((IsPoly.const 0).le PMap.snd.scalar).congr fun w => by
      rw [Subsingleton.elim w.1.1 w.1.2,dist_self]
  | n + 1 => (balls_aux n).prod balls_real

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma poly_coord {n : ℕ} (i : Fin n) : IsPoly (fun x : V n => x i) :=
  IsPoly.linear (EuclideanSpace.proj i).toLinearMap

theorem balls_euclidean (n : ℕ) : Balls (V n) := by
  let A := (V n × V n) × ℝ
  have hx : PMap (fun w : A => w.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun w : A => w.1.2) := PMap.snd.comp PMap.fst
  have ha : IsPoly (fun w : A => w.2) := PMap.snd.scalar
  have h : IsPoly (fun w : A => ∑ i : Fin n, (w.1.1 i - w.1.2 i)^2) :=
    IsPoly.sum _ (z := fun i (w : A) => (w.1.1 i - w.1.2 i)^2)
      fun i _ => (((poly_coord i).comp hx).sub ((poly_coord i).comp hy)).pow 2
  refine (((IsPoly.const 0).le ha).and (h.le (ha.pow 2))).congr fun z => ?_
  simp only [EuclideanSpace.dist_eq,Real.sqrt_le_iff,Real.dist_eq,sq_abs]

end
end StructureCompetition.Intrinsic
