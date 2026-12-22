module

public import StructureCompetition.BinaryForms.RigidMotion

/-! Transport of local upper bounds and an exact angular model of the diagonal cubic orbit. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d q : ℕ} {P Q : ℝ[X]} {a b e : ℝ}

theorem Motion.ratio_eq (h : Motion d a b e P Q) (ha : |a|=1) (he : |e|=1)
    (hp : Form d P) (hq : Form d Q) : ratio d Q=ratio d P := by
  rw [ratio,ratio,h.spectral_eq ha he,h.bombieri_eq ha he hp hq]

theorem Motion.limit (h : Motion d a b e P Q) (ha : |a|=1) (he : |e|=1)
    (hp : Form d P) (hq : Form d Q) (hv : ImprovementLimit d Q q) :
    ImprovementLimit d P q := by
  obtain ⟨C,hC,hv⟩ := hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with δ hδ U hu hn hd
  obtain ⟨V,hV,hg⟩ := hu.move a b he
  have hn' : V≠0 := by
    have h₁ := (hg.spectral_eq ha he).trans_gt (spectral_pos hu hn)
    intro hz
    obtain ⟨x,_,hx⟩ := spectral_contact d V
    rw [←hx,hz] at h₁
    simp [traceForm,hom] at h₁
  have hi := hδ V hV hn' (((hg.sub h).bombieri_eq ha he (hu.sub hp) (hV.sub hq)).trans_le hd)
  rwa [hg.ratio_eq ha he hu hV,h.ratio_eq ha he hp hq] at hi

def diagonalCubic : ℝ[X] := 1+X^3

theorem diagonal_axes : diagonalCubic=twoAxes 3 0 (π/2) 1 1 := by
  simp [diagonalCubic,twoAxes,axis,atom,lin]

theorem diagonal_pair : DoubleAxis 3 diagonalCubic :=
  ⟨0,⟨by linarith [pi_pos],by linarith [pi_pos]⟩,π/2,vertical_mem,
    by rw [zero_sub,cos_neg,cos_pi_div_two],1,1,abs_one,abs_one,diagonal_axes⟩

theorem DoubleAxis.normal (h : DoubleAxis 3 P) :
    Form 3 P ∧ spectral 3 P=1 ∧ energy 3 P=2 := by
  obtain ⟨s,hs,t,ht,ho,a,b,ha,hb,rfl⟩ := h
  exact ⟨axes_form _ _ _ _ _,(axes_support (by decide : 2≤3) hs ht ho ha hb).unit,
    two_energy ho ha hb (by decide)⟩

theorem DoubleAxis.model (h : DoubleAxis 3 P) :
    Related (traceForm 3 P) (traceForm 3 diagonalCubic) := by
  have he : traceForm 3 diagonalCubic=reference 3 2 true := by
    funext x
    rw [diagonal_axes,axes_trace]
    simp [reference,orientation,cos_sub_pi_div_two]
  rw [he]
  obtain ⟨s,_,t,_,ho,a,b,ha,hb,rfl⟩ := h
  let e := a*b*sin (t-s)
  have hv : |e|=1 := by rw [show e=_ from rfl,abs_mul,abs_mul,ha,hb,axis_right_angle ho];norm_num
  apply axes_action ho ha hv
  rw [signed_odd hv (by decide),signed_odd (axis_right_angle ho) (by decide)]
  change b*sin (t-s)=a*1*(a*b*sin (t-s))
  linarith only [congrArg (fun z => z*b*sin (t-s)) (signed_square ha)]

end
end StructureCompetition.BinaryForms
