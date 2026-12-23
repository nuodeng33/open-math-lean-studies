module

public import StructureCompetition.SignedGluing.TrialHeads

/-!
# Regularity of the ten-row inverse

FIVE-JOINT.md §1. The ten normalized rows are polynomial data.
Track the residual h separately before dividing.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure TableRules (x : TrialSpace) : Prop where
  u : TrialScalar x (fun y => (trialTable y).u)
  v : TrialScalar x (fun y => (trialTable y).v)
  w : TrialScalar x (fun y => (trialTable y).w)
  d : TrialScalar x (fun y => (trialTable y).delta)
  e : TrialScalar x (fun y => (trialTable y).epsilon)
  a : TrialScalar x (fun y => (trialTable y).a)
  b : TrialScalar x (fun y => (trialTable y).b)
  c : TrialScalar x (fun y => (trialTable y).c)

variable {x : TrialSpace}

theorem window.rules (h : window x) : TableRules x := by
  have hf := h.top_rule
  have hg := h.low_rule
  have two := TrialScalar.const (x:=x) 2
  have hs := (hf 22).div_const 2
  have ht := (hf 21).div_const 2
  have hk := ((hf 19).sub ((two.mul hs).mul ht)).div_const 2
  have hj := (hf 20).sub (hs.pow 2)
  have hu := hg 6
  have hv := hg 5
  have hw := hg 3
  have ha := (((hf 18).sub (ht.pow 2)).sub (hj.mul (hs.add hu))).div_const 2
  have hb := (((hf 17).sub ((two.mul hs).mul hk)).sub (hj.mul (ht.add hv))).div_const 2
  have hh := ((hk.add hw).add (hs.mul hv)).add (ht.mul hu)
  have hc := ((((hf 15).sub ((two.mul hs).mul hb)).sub ((two.mul ht).mul ha)).sub
    (hj.mul hh)).div_const 2
  exact ⟨hu,hv,hw,hs.sub hu,ht.sub hv,ha,hb,hc⟩

theorem TableRules.res (h : TableRules x) :
    TrialScalar x (fun y => (trialTable y).res) :=
  ((h.w.sub (h.u.mul h.e)).sub (h.v.mul h.d)).add (((TrialScalar.const 2).mul h.d).mul h.e)

theorem TableRules.rowOne (h : TableRules x) :
    TrialScalar x (fun y => (trialTable y).rowOne) :=
  (h.b.sub (h.w.mul h.d)).add ((h.u.mul h.v).mul h.d)

theorem TableRules.rowTwo (h : TableRules x) :
    TrialScalar x (fun y => (trialTable y).rowTwo) :=
  (h.a.sub (h.v.mul h.e)).add ((h.u.pow 2).mul h.d)

theorem window.rowFour (h : window x) :
    TrialScalar x (fun y => (trialTable y).rowFour) := by
  have t := h.rules
  have r := (((t.d.mul t.rowOne).add (t.e.mul t.rowTwo)).sub ((t.u.mul t.d).mul t.w)).sub t.c
  exact r.div t.res h.2.2.2

end
end StructureCompetition.SignedGluing
