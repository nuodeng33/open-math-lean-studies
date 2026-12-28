module

public import Ch4.Singular

@[expose] public section

/-! Chapter 4 §4.5. On the regular locus an arbitrary pair of columns and
the remaining scalar discrepancy are independent smooth coordinates. The
prefix and all coefficients of the degree-twelve readout stay fixed. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon
noncomputable section

def atB (z : Data) := -(z.2.1 2) / z.1 4
def read (z : Data) : Coordinates :=
  (z.2.1 3 + z.1 7 * atB z, x z, y z (atB z))

def replaceX (z : Data) (v : Triple) : Data :=
  (z.1,![v 0-z.1 5,v 1-z.1 6,v 2-z.1 7,z.2.1 3],z.2.2)

def restore (z : Data) (r : Coordinates) : Data :=
  let q := replaceX z r.2.1
  let w := adjust q (atB q) r.2.2
  (w.1,Function.update w.2.1 3 (r.1 + w.2.1 3),w.2.2)

theorem atB_first {z : Data} (h : z.1 4 ≠ 0) : -z.1 4 * atB z = z.2.1 2 := by
  rw [atB]; field_simp

theorem selected_atB {z : Data} {b : ℝ} (h : z.1 4 ≠ 0) (hb : linear z b) :
    atB z = b := by
  rw [atB,hb.1]; field_simp

theorem rank_iff {z : Data} (h : z.1 4 ≠ 0) : criterion z ↔ RankOne (read z) := by
  constructor
  · rintro (⟨b,hb,hp⟩ | hi)
    · rw [RankOne,read,selected_atB h hb]
      exact ⟨by simp [hb.2],hp⟩
    exact (h hi.1).elim
  rintro ⟨he,hp⟩
  change z.2.1 3 + z.1 7 * atB z = 0 at he
  exact Or.inl ⟨atB z,⟨(atB_first h).symm,by linarith only [he]⟩,hp⟩

theorem replaceX_id (z : Data) : replaceX z (x z) = z := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  fin_cases i <;> simp [replaceX,x]

theorem restore_id {z : Data} (h : z.1 4 ≠ 0) : restore z (read z) = z := by
  simp only [restore,read,replaceX_id]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [adjust,Function.update,atB_first h]
  funext i
  fin_cases i <;> simp [adjust]

theorem restore_prefix (z : Data) (r : Coordinates) : (restore z r).1 = z.1 := rfl

theorem restore_exact {z : Data} (h : z.1 4 ≠ 0) {v w : Triple} {k : ℝ}
    (hk : w = k • v) :
    restore z (0,v,w) ∈ realized := by
  let q := replaceX z v
  have hq : q.1 4 ≠ 0 := h
  have he : restore z (0,v,w) = adjust q (atB q) w := by
    simp only [restore,zero_add,Function.update_eq_self,q]
  rw [he]
  refine ⟨h,atB q,k,adjusted_linear ..,?_⟩
  have hx : atScale q (atB q) = v := by
    rw [atScale,atB_first hq]
    funext i
    fin_cases i <;> simp [q,replaceX]
  rw [adjusted_x,adjusted_y,hx,hk]

theorem smooth_column (q : Data × ℝ) :
    ContDiffAt ℝ 1 (fun r : Data × ℝ => y r.1 r.2) q := by
  have hz : ContDiffAt ℝ 1 (fun r : Data × ℝ => Z r.1.1) q := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [Z,ρ] <;> fun_prop
  have hn : ContDiffAt ℝ 1 (fun r : Data × ℝ => n r.1 r.2) q :=
    (by unfold n; fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [y,second,third,first,c,f] <;> fun_prop

theorem smooth_read {z : Data} (h : z.1 4 ≠ 0) : ContDiffAt ℝ 1 read z := by
  have hb : ContDiffAt ℝ 1 atB z := by unfold atB; fun_prop (disch:=assumption)
  have hx : ContDiffAt ℝ 1 x z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [x] <;> fun_prop
  have hy : ContDiffAt ℝ 1 (fun t => y t (atB t)) z :=
    ContDiffAt.fun_comp (g:=fun r : Data × ℝ => y r.1 r.2)
      (f:=fun t => (t,atB t)) z (smooth_column _) (contDiffAt_id.prodMk hb)
  exact ContDiffAt.prodMk (by fun_prop) (hx.prodMk hy)

def rebuild (u : Data × ℝ × Triple) := adjust u.1 u.2.1 u.2.2

def adjustRow (u : (Data × ℝ × Triple) × Triple) : Data :=
  (u.1.1.1,![u.1.1.2.1 0,u.1.1.2.1 1,-u.1.1.1 4*u.1.2.1,-u.1.1.1 7*u.1.2.1],
   ![u.1.1.2.2 0,u.1.1.2.2 1,u.1.1.2.2 2,u.1.1.2.2 3+(u.1.2.2 0-u.2 0),
      u.1.1.2.2 4+(u.1.2.2 1-u.2 1),u.1.1.2.2 5+(u.1.2.2 2-u.2 2)])

theorem smooth_adjustRow (u : (Data × ℝ × Triple) × Triple) : ContDiffAt ℝ 1 adjustRow u := by
  unfold adjustRow
  refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk ?_ ?_)
  all_goals
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop

def oldColumn (u : Data × ℝ × Triple) := y u.1 u.2.1

theorem smooth_oldColumn (u : Data × ℝ × Triple) : ContDiffAt ℝ 1 oldColumn u := by
  let f : Data × ℝ × Triple → Data × ℝ := fun t => (t.1,t.2.1)
  have hf : ContDiffAt ℝ 1 f u := by unfold f; fun_prop
  exact (smooth_column (f u)).comp u hf

theorem smooth_rebuild (u : Data × ℝ × Triple) : ContDiffAt ℝ 1 rebuild u := by
  let f := fun t : Data × ℝ × Triple => (t,oldColumn t)
  have hf : ContDiffAt ℝ 1 f u := contDiffAt_id.prodMk (smooth_oldColumn u)
  exact (smooth_adjustRow (f u)).comp u hf

#print axioms adjustRow
#print axioms smooth_adjustRow
#print axioms oldColumn
#print axioms smooth_oldColumn

def shiftLast (u : Data × ℝ) : Data :=
  (u.1.1,Function.update u.1.2.1 3 (u.2 + u.1.2.1 3),u.1.2.2)

theorem smooth_shiftLast (u : Data × ℝ) : ContDiffAt ℝ 1 shiftLast u := by
  unfold shiftLast
  refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk ?_ (by fun_prop))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [Function.update] <;> fun_prop

theorem smooth_restore (u : Data × Coordinates) (hu : u.1.1 4 ≠ 0) :
    ContDiffAt ℝ 1 (fun v : Data × Coordinates => restore v.1 v.2) u := by
  let Q := fun v : Data × Coordinates => replaceX v.1 v.2.2.1
  have hq : ContDiffAt ℝ 1 Q u := by
    unfold Q replaceX
    refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk ?_ (by fun_prop))
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hb : ContDiffAt ℝ 1 (fun v => atB (Q v)) u :=
    (by unfold atB; fun_prop (disch:=exact hu))
  let R := fun v : Data × Coordinates => (Q v,atB (Q v),v.2.2.2)
  have hr : ContDiffAt ℝ 1 R u := hq.prodMk (hb.prodMk (by fun_prop))
  have hw := (smooth_rebuild (R u)).fun_comp u hr
  exact ContDiffAt.fun_comp (g:=shiftLast) (f:=fun v => (rebuild (R v),v.2.1)) u
    (smooth_shiftLast _) (hw.prodMk (by fun_prop))

#print axioms rebuild
#print axioms smooth_rebuild
#print axioms shiftLast
#print axioms smooth_shiftLast
#print axioms atB
#print axioms read
#print axioms replaceX
#print axioms restore
#print axioms atB_first
#print axioms selected_atB
#print axioms rank_iff
#print axioms replaceX_id
#print axioms restore_id
#print axioms restore_prefix
#print axioms restore_exact
#print axioms smooth_column
#print axioms smooth_read
#print axioms smooth_restore
end
end MultiplicationBudget.RegularB
