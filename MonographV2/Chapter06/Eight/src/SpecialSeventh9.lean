import TwelveSeventhHistories
/-! EIGHT-FLAGS §2 exceptional history 9. The missing row 40 of W drops
the linear part of an actual difference of two 24-by-24 products. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096

def ninthBase : GateWord := [(24,24,48),(16,8,24),(8,8,16)]++e8s
def ninthMiddle : GateWord := (24,24,32)::ninthBase
def ninthWord : GateWord := (32,24,56)::ninthMiddle

private theorem special9 {F V : Reg} {f g : ℝ[X]}
    (h1 : (1:ℝ[X])∈F) (prev : GateHistory ninthBase V) (hc : Control F V)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=24) (dg : g.natDegree=24)
    (hn : f*g∉V) (hnew : Funded (augment V (f*g)) (insert 32 (gatePivots ninthBase))
      (gateSpent ninthMiddle)) : Control F (augment V (f*g)) := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  obtain ⟨w,_,nw,_,_⟩ := hnew
  obtain ⟨u,v,U,T,uv⟩ := old_pair 24 prev (by decide)
  let A := f-u
  let B := g-u
  let Cc := v-u
  let D := A+B-Cc
  let q := f*g-u*v
  have A0 : A∈V := V.sub_mem hf.mem U.mem
  have B0 : B∈V := V.sub_mem hg.mem U.mem
  have C0 : Cc∈V := V.sub_mem T.mem U.mem
  have D0 : D∈V := V.sub_mem (V.add_mem A0 B0) C0
  have prev16 : previous (gatePivots ninthBase) 24=16 := by decide
  have A1 := (show SameRow V 24 f from ⟨hf.mem,hf.monic,df⟩).difference U rows
  have B1 := (show SameRow V 24 g from ⟨hg.mem,hg.monic,dg⟩).difference U rows
  have C1 := T.difference U rows
  rw [prev16] at A1 B1 C1
  have D1 : D.natDegree≤16 := (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le A1 B1)) C1)
  have AB1 : (A*B).natDegree≤32 := natDegree_mul_le.trans (Nat.add_le_add A1 B1)
  have e1 : q=u*D+A*B := by dsimp [q,D,Cc,A,B];ring
  have up40 : q.natDegree≤40 := by
    rw [e1];exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add U.degree.le D1)) (by omega))
  have qm : q∈augment V (f*g) := (augment V (f*g)).sub_mem (new_mem _ _) (old_mem uv)
  have qnot : q∉V := fun qV=> hn ((sub_add_cancel (f*g) (u*v)) ▸ V.add_mem qV uv)
  have qne : q≠0 := fun h=>qnot (h ▸ V.zero_mem)
  have piv := nw.shape q qm qne
  have cap : ∀ j∈ insert 32 (gatePivots ninthBase), j≤40→j≤32 := by decide
  have up32 := cap _ piv up40
  have ud : (u*D).natDegree≤32 := by
    rw [show u*D=q-A*B by rw [e1,add_sub_cancel_right]]
    exact (natDegree_sub_le ..).trans (max_le up32 AB1)
  have down : D.natDegree≤8 := by
    by_cases hD : D=0
    · simp [hD]
    rw [natDegree_mul U.normal.ne_zero hD,U.degree] at ud
    omega
  have us : u∈F^3 := by
    have t:=hc u U.mem
    rw [U.degree] at t
    exact t
  have ds : D∈F^1 := raised h1 (wmono down) (hc D D0)
  have as' : A∈F^2 := raised h1 (wmono A1) (hc A A0)
  have bs' : B∈F^2 := raised h1 (wmono B1) (hc B B0)
  have qs : q∈F^4 := e1 ▸ (F^4).add_mem (product_level h1 us ds (by decide)) (product_level h1 as' bs' (by decide))
  have qd : q.natDegree=32 := by
    apply Nat.le_antisymm up32
    by_contra! h
    exact qnot ((pivot_slice_stable rows nw le_sup_left h).mp qm)
  have eq : augment V (f*g)=augment V q := augment_eq (show f*g-q∈V by dsimp [q];rw [sub_sub_cancel];exact uv)
  exact high_preserve rows nw eq qd qs h1 hc

theorem ninth_control {V} (h : GateHistory ninthWord V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  cases h with
  | push mid hf hg df dg hn m pay =>
    cases mid with
    | push old Hf Hg Df Dg Hn _ Pay =>
      obtain ⟨t,H,hm,hd,ha,hc⟩ := allowed_suffix (s:=[(24,24,48),(16,8,24),(8,8,16)]) old (by decide)
      have one : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
      have h' := special9 one old hc Hf Hg Df Dg Hn Pay
      exact ⟨t,H,hm,hd,ha,step_control one (.push old Hf Hg Df Dg Hn (by assumption) Pay) hf hg df dg hn pay m.2.2.2.2.1 h' (by decide)⟩

theorem ninth_dependent {V} (h : GateHistory ninthWord V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨t,H,hm,hH,ha,hc⟩ := ninth_control h
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

#print axioms ninth_dependent
end
end MF25.ChapterSix.RealHistory
