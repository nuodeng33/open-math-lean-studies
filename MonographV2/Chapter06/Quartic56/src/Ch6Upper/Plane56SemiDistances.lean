import Ch6Upper.Plane56BaseData
import Hist56.PhysicalChain

/-! Strict sublevels of distance in the reduced Euclidean metrics.
The witnesses are true program outputs, with no closure or compactness
assumption on their parameters. -/
namespace Ch6Upper.Plane56.QuarticData
open Set Metric MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open StructureCompetition.RealProjection
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 3900000

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem base_sq {x y : E → Base} (hx : PMap x) (hy : PMap y) :
    IsPoly (fun z => dist (x z) (y z)^2) := by
  have e (z : E) : dist (x z) (y z)^2 = ∑ i : Fin 51, (x z i - y z i)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq,sq_abs]
  simp_rw [e]
  exact IsPoly.sum Finset.univ fun i _ =>
    (((base_coord i).comp hx).sub ((base_coord i).comp hy)).pow 2

theorem plane_sq {x y : E → Base} {a b : E → ℝ}
    (hx : PMap x) (hy : PMap y) (ha : IsPoly a) (hb : IsPoly b) :
    IsPoly (fun z => dist (pair (x z) (a z)) (pair (y z) (b z))^2) := by
  have e (z : E) : dist (pair (x z) (a z)) (pair (y z) (b z))^2 =
      dist (x z) (y z)^2 + (a z-b z)^2 := by
    rw [WithLp.prod_dist_eq_of_L2,Real.sq_sqrt (by positivity)]
    change dist (x z) (y z)^2 + dist (a z) (b z)^2 = _
    rw [Real.dist_eq,sq_abs]
  simp_rw [e]
  exact (base_sq hx hy).add ((ha.sub hb).pow 2)

theorem positive_lt {f t : E → ℝ} (hf : IsPoly (fun z => (f z)^2))
    (hn : ∀ z, 0 ≤ f z) (ht : IsPoly t) :
    Semi (fun z => f z < t z) := by
  apply (ht.positive.and (hf.lt (ht.pow 2))).congr
  intro z
  constructor
  · exact fun h => (sq_lt_sq₀ (hn z) h.1.le).mp h.2
  · intro h
    have p := (hn z).trans_lt h
    exact ⟨p,(sq_lt_sq₀ (hn z) p.le).mpr h⟩

theorem horizontal_lt : Semi (fun x : Base × ℝ => eH56 x.1 < x.2) := by
  let Z := (Base × ℝ) × Base
  have pf : PMap (fun x : Z => x.1) := PMap.fst
  have ps : PMap (fun x : Z => x.2) := PMap.snd
  have d : IsPoly (fun x : Z => dist x.1.1 x.2 ^ 2) :=
    base_sq (PMap.fst.comp pf) ps
  have s : Semi (fun x : Z => x.2 ∈ horizontalBases ∧ dist x.1.1 x.2 < x.1.2) :=
    (horizontal_semi.preimage ps).and
      (positive_lt (f:=fun x : Z => dist x.1.1 x.2) d (fun _ => dist_nonneg)
        (PMap.snd.comp pf).scalar)
  refine s.exists_vector.congr fun x => ?_
  rw [eH56,infDist_closure,infDist_lt_iff ⟨_,horizontal_anchor⟩]

def pointError (x : Base) (a : ℝ) := infDist (pair x a) (closure rawTilted)

theorem tilted_lt : Semi (fun x : (Base × ℝ) × ℝ =>
    pointError x.1.1 x.1.2 < x.2) := by
  let Z := ((Base × ℝ) × ℝ) × (Base × ℝ)
  let err (x : Z) := dist (pair x.1.1.1 x.1.1.2) (pair x.2.1 x.2.2)
  have pf : PMap (fun x : Z => x.1) := PMap.fst
  have ps : PMap (fun x : Z => x.2) := PMap.snd
  have pl : PMap (fun x : Z => x.1.1) := PMap.fst.comp pf
  have d : IsPoly (fun x => (err x)^2) := plane_sq
    (PMap.fst.comp pl) (PMap.fst.comp ps)
    (PMap.snd.comp pl).scalar (PMap.snd.comp ps).scalar
  have s : Semi (fun x : Z => pair x.2.1 x.2.2 ∈ rawTilted ∧ err x < x.1.2) :=
    (tilted_semi.preimage ps).and
      (positive_lt (f:=err) d (fun _ => dist_nonneg) (PMap.snd.comp pf).scalar)
  refine s.exists_vector.congr fun x => ?_
  rw [pointError,infDist_closure,infDist_lt_iff ⟨_,tilted_anchor 0⟩]
  constructor
  · rintro ⟨⟨y,b⟩,h,e⟩
    exact ⟨pair y b,h,e⟩
  · rintro ⟨y,h,e⟩
    have eta : pair y.fst y.snd = y := rfl
    refine ⟨(y.fst,y.snd),?_,?_⟩
    · change pair y.fst y.snd ∈ _
      rwa [eta]
    · change dist _ (pair y.fst y.snd) < _
      rwa [eta]

#print axioms base_sq
#print axioms plane_sq
#print axioms horizontal_lt
#print axioms tilted_lt
end
end Ch6Upper.Plane56.QuarticData
