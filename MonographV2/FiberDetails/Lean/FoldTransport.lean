import StructureCompetition.IsolatedGaps.Smooth
import StructureCompetition.IsolatedGaps.OpenMiss

/-! Pivot coefficients of an old readout can be moved between two prefixes
without selecting a basis inverse. The fifth row is unchanged. -/
namespace StructureCompetition.IsolatedGaps.BasicChart
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.RealProjection
open Polynomial Filter Topology
open scoped Polynomial
noncomputable section

def move (l : Level) (P Q : Prefix) (p : ℝ[X]) :=
  p - strip P l p + strip Q l p

variable (l : Level) (P Q : Prefix) (p : ℝ[X])

theorem strip_move : strip P l (move l P Q p) = strip Q l p := by
  apply ((strip_rule P l).eq_iff ((strip_rule Q l).cleared p)).mpr
  rw [move,add_sub_cancel_right]
  exact (strip_rule P l).difference p

theorem move_back : move l Q P (move l P Q p) = p := by
  let a := strip P l p
  let b := strip Q l p
  have hd := (strip_rule Q l).cleared p
  have hk := (strip_rule P l).cleared p
  have hq : strip Q l (move l P Q p) = b - (a - b) := by
    apply ((strip_rule Q l).eq_iff (hd.sub (hk.sub hd))).mpr
    rw [show move l P Q p - (b-(a-b)) = p-strip Q l p by unfold move a b; abel]
    exact (strip_rule Q l).difference p
  rw [move,hq,strip_move]
  unfold move a b
  abel

theorem move_height (h : p.natDegree ≤ l.degree-4) :
    (move l P Q p).natDegree < l.degree-3 := by
  have hn := l.degree_pos
  have ha := (strip_bare P l h).1
  have hb := (strip_bare Q l h).1
  exact (natDegree_add_le _ _).trans_lt
    (max_lt ((natDegree_sub_le _ _).trans_lt (by omega)) (by omega))

def changeBase (l : Level) (P Q : Space l → Prefix) (x : Space l) : Space l :=
  (x.1,coordinates (l.degree-3) (move l (P x) (Q x) (make x.2)))

def refP (l : Level) (_ : Space l) := normal l 0 0 1

def actual (l : Level) (σ : Side) (x : Space l) := normal l x.1 (fifth l x) σ.code

variable (A B : Space l → Prefix) (x : Space l)

theorem moved_poly :
    make (changeBase l A B x).2 = move l (A x) (B x) (make x.2) :=
  make_inv (move_height _ _ _ _ ((make_height x.2).trans (by omega)))

theorem move_fifth : fifth l (changeBase l A B x) = fifth l x := by
  unfold fifth
  rw [moved_poly,move,coeff_add,coeff_sub,strip_fifth,strip_fifth,sub_self,zero_add]

theorem move_actual (σ : Side) :
    actual l σ (changeBase l A B x) = actual l σ x := by
  unfold actual
  rw [move_fifth]
  rfl

theorem inverse (ha : A (changeBase l A B x) = A x) (hb : B (changeBase l A B x) = B x) :
    changeBase l B A (changeBase l A B x) = x := by
  refine Prod.ext rfl ?_
  change coordinates _ (move l (B (changeBase l A B x)) (A (changeBase l A B x)) (make (changeBase l A B x).2)) = x.2
  rw [ha,hb,moved_poly,move_back]
  exact funext (make_get x.2)

def push (l : Level) (σ : Side) := changeBase l (actual l σ) (refP l)

def pull (l : Level) (σ : Side) := changeBase l (refP l) (actual l σ)

theorem push_pull (σ : Side) : push l σ (pull l σ x) = x :=
  inverse _ _ _ _ rfl (move_actual _ _ _ _ _)

theorem pull_push (σ : Side) : pull l σ (push l σ x) = x :=
  inverse _ _ _ _ (move_actual _ _ _ _ _) rfl

theorem change_smooth
    (ha : Rows (fun x => (A x).H) ∧ Rows (fun x => (A x).L))
    (hb : Rows (fun x => (B x).H) ∧ Rows (fun x => (B x).L)) :
    ContDiff ℝ 1 (changeBase l A B) := by
  have h : Rows (fun x => move l (A x) (B x) (make x.2)) :=
    ((make_rows_snd l).sub (rows_strip l ha.1 ha.2 (make_rows_snd l))).add
      (rows_strip l hb.1 hb.2 (make_rows_snd l))
  exact contDiff_fst.prodMk (contDiff_pi.mpr (fun i => poly_smooth (h i.val)))

theorem push_smooth (σ : Side) : ContDiff ℝ 1 (push l σ) :=
  change_smooth l _ _ (prefix_rows l σ.code PMap.fst.scalar (fifth_poly l))
    ⟨Rows.fixed (normal l 0 0 1).H,Rows.fixed (normal l 0 0 1).L⟩

theorem pull_smooth (σ : Side) : ContDiff ℝ 1 (pull l σ) :=
  change_smooth l _ _ ⟨Rows.fixed (normal l 0 0 1).H,Rows.fixed (normal l 0 0 1).L⟩
    (prefix_rows l σ.code PMap.fst.scalar (fifth_poly l))

end
end StructureCompetition.IsolatedGaps.BasicChart
