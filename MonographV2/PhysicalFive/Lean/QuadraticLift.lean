import FiniteRealGerms
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
abbrev Q := ℝ×ℝ
inductive E where
 | lit (a:ℝ) | v | y | add (f g:E) | mul (f g:E)
def E.val (v y:ℝ) : E→ℝ
 | .lit a => a | .v => v | .y => y | .add f g=> f.val v y + g.val v y | .mul f g=>f.val v y*g.val v y
def E.yy : E→E
 | .lit _ | .v => .lit 0 | .y => .lit 1 | .add f g=>.add f.yy g.yy | .mul f g=>.add (.mul f.yy g) (.mul f g.yy)
def E.vv : E→E
 | .lit _ | .y => .lit 0 | .v => .lit 1 | .add f g=>.add f.vv g.vv | .mul f g=>.add (.mul f.vv g) (.mul f g.vv)
def qm (p x y:Q):Q:=(x.1*y.1-p.2*x.2*y.2,x.1*y.2+x.2*y.1+p.1*x.2*y.2)
def E.lift (p x:Q) : E→Q
 | .lit a => (a,0) | .v => (0,1) | .y => x | .add f g => f.lift p x+g.lift p x | .mul f g => qm p (f.lift p x) (g.lift p x)
def evalRoot (t:ℝ) (x:Q) := x.1+t*x.2
theorem eval_lift (p x:Q) (t:ℝ) (ht:t^2=p.1*t-p.2) (f:E) :
 evalRoot t (f.lift p x)=f.val t (evalRoot t x) := by
 induction f with
 | lit => simp [evalRoot,E.lift,E.val]
 | v => simp [evalRoot,E.lift,E.val]
 | y => rfl
 | add f g hf hg => rw [E.val,←hf,←hg];simp [evalRoot,E.lift];ring
 | mul f g hf hg => rw [E.val,←hf,←hg];simp only [E.lift,qm,evalRoot];linear_combination -(f.lift p x).2*(g.lift p x).2*ht

theorem dual_lift (x:Q) (f:E) :
 f.lift (0,0) x = (f.val 0 x.1, f.vv.val 0 x.1+x.2*f.yy.val 0 x.1) := by
 induction f with
 | lit a => simp [E.lift,E.val,E.yy,E.vv]
 | v => simp [E.lift,E.val,E.yy,E.vv]
 | y => ext <;> simp [E.lift,E.val,E.yy,E.vv]
 | add f g hf hg => rw [E.lift,hf,hg];ext <;> simp [E.val,E.yy,E.vv] ; ring
 | mul f g hf hg => rw [E.lift,hf,hg];ext <;> simp [qm,E.val,E.yy,E.vv] ; ring

theorem deriv_val (f:E) (v y:ℝ) : HasDerivAt (fun t=>f.val v t) (f.yy.val v y) y := by
 induction f with
 | lit a => simpa [E.val,E.yy] using hasDerivAt_const y a
 | v => simpa [E.val,E.yy] using hasDerivAt_const y v
 | y => simpa [E.val,E.yy] using hasDerivAt_id' y
 | add f g hf hg => exact hf.add hg
 | mul f g hf hg => exact hf.mul hg
attribute [local fun_prop] analyticAt_fst analyticAt_snd
theorem lift_analytic (f:E) (a:Q×Q) : AnalyticAt ℝ (fun s:Q×Q=>f.lift s.1 s.2) a := by
 induction f with
 | lit => exact analyticAt_const
 | v => exact analyticAt_const
 | y => exact analyticAt_snd
 | add f g hf hg => exact hf.add hg
 | mul f g hf hg =>
   change AnalyticAt ℝ (fun s:Q×Q=>qm s.1 (f.lift s.1 s.2) (g.lift s.1 s.2)) a
   unfold qm
   have f1:=analyticAt_fst.comp hf
   have f2:=analyticAt_snd.comp hf
   have g1:=analyticAt_fst.comp hg
   have g2:=analyticAt_snd.comp hg
   fun_prop
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
