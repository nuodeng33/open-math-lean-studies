module
public import HundredOriginalFullPrep
public import TraceRebase
public import SameTraceOriginal
public import RollingFourier.GlobalAccounting
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags ProjectiveSections
open scoped NNReal
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)

def origK : ℝ := (n:ℝ)/logTwo n

def originalDeficient (p:ℕ) : Prop :=
  ∃ j0 < prepLevels sched.d p,
    isDeficient P (availGates P (origK (n:=n)) (sched.w_start p j0) (sched.w_end p j0))
      (origK (n:=n))
      (thetaLevel (origK (n:=n)) (sched.L p)
        (canonWold (origK (n:=n)) sched.L sched.d p (j0+1)) (j0+1))

def originalTagOK (R:ℕ→ℕ→ℝ) (tr:TaggedRow) : Prop :=
    tr.data.rel=(n:ℝ)^(-1/5:ℝ) ∧ tr.data.err≤2*(n:ℝ)^(-12:ℝ) ∧
    tr.data.eps≤102400*((tr.level:ℝ)^2*(origK (n:=n))/
      (thetaLevel (origK (n:=n)) (sched.L tr.prep)
        (canonWold (origK (n:=n)) sched.L sched.d tr.prep tr.level) tr.level *
       sched.L tr.prep * canonWold (origK (n:=n)) sched.L sched.d tr.prep tr.level)) *
      (R tr.prep tr.level/(origK (n:=n))^2) +
      386*(1/(sched.L tr.prep)^2+(n:ℝ)^(-1/10:ℝ))

/-- Every actual local prep retains its original Reach state, actual
ordinary/sampling action string, and absolute sampling positions. -/
structure OriginalSegment (p:ℕ) where
  hp : p∈Icc 1 sched.g
  before : Reach P (sched.b_start (p+1))
  act : ℕ→Option (ℕ×ℕ)
  pos : ℕ→Finset ℕ
  Rrows : ℕ→ℝ
  hRnn : ∀ j∈Icc 1 (prepLevels sched.d p),0≤Rrows j
  hRsum : (∑ j∈Icc 1 (prepLevels sched.d p),Rrows j) ≤
    ∑ u∈(range (sched.b_end (p+1)-sched.b_start (p+1))).filter (fun u=>act u=none),
      routeOrdinaryLoss valid before act u
  hpos : ∀ j∈Icc 1 (prepLevels sched.d p),
    (pos j).card=poolSize (origK (n:=n)) (sched.L p) j ∧
    ∀ u∈pos j,allowed P (availGates P (origK (n:=n)) (sched.w_start p (j - 1)) (sched.w_end p (j - 1))) (origK (n:=n)) (thetaLevel (origK (n:=n)) (sched.L p) (canonWold (origK (n:=n)) sched.L sched.d p j) j) u
  hact:∀ u<sched.b_end (p+1)-sched.b_start (p+1),
    (act u).isSome=true ↔ sched.b_start (p+1)+u∈(Icc 1 (prepLevels sched.d p)).biUnion pos
  hdef:(∀ j∈Icc 1 (prepLevels sched.d p),∀ u∈pos j,
      2*origK (n:=n)-(P.loss ⊤ u:ℝ)≤thetaLevel (origK (n:=n)) (sched.L p)
      (canonWold (origK (n:=n)) sched.L sched.d p j) j*origK (n:=n)) ∨ originalDeficient sched p

namespace OriginalSegment

def after {p:ℕ} (seg:OriginalSegment valid sched p) : Reach P (sched.b_end (p+1)) :=
  let hrg:=sched.hb_range (p+1) (mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 seg.hp).2; omega⟩)
  let rep:=replayPrefix valid seg.before seg.act (sched.b_end (p+1)-sched.b_start (p+1)) (by omega)
  ⟨rep.val,by
    have he : sched.b_start (p+1)+(sched.b_end (p+1)-sched.b_start (p+1))=sched.b_end (p+1):=by omega
    simpa only [he] using rep.property⟩

theorem before_subset_after {p:ℕ} (seg:OriginalSegment valid sched p) :
    seg.before.val ⊆ (seg.after valid hp_cut sched).val := by
  unfold after
  have hrg:=sched.hb_range (p+1) (mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 seg.hp).2; omega⟩)
  exact replayPrefix_persists valid seg.before seg.act 0 _ (Nat.zero_le _) (by omega)


def ordinaryLoss {p:ℕ} (seg:OriginalSegment valid sched p) : ℝ :=
  ∑ u∈(range (sched.b_end (p+1)-sched.b_start (p+1))).filter (fun u=>seg.act u=none),
    routeOrdinaryLoss valid seg.before seg.act u

theorem ordinaryLoss_nn {p:ℕ} (seg:OriginalSegment valid sched p) : 0≤seg.ordinaryLoss valid sched :=
  sum_nonneg (fun u _=>routeOrdinaryLoss_nonneg valid seg.before seg.act u)

end OriginalSegment

include valid hp_cut in
theorem prep_support_bound {p:ℕ} (hs:0<s_real) (hp:p∈Icc 1 sched.g)
    (before:Reach P (sched.b_start (p+1))) (A:Finset ℕ) (hA:A⊆before.val) :
    A.card≤n := by
  have hd1:= (canonD_specs (sched.L p) (orig_sched_L_ge_pow100 sched hs p hp)).1
  rw [←sched.hd_eq p hp] at hd1
  have hlen:0<prepLevels sched.d p:=by unfold prepLevels; split_ifs <;> omega
  have hw:=sched.hw_range p hp 0 hlen
  have hb:=sched.hb_range (p+1) (mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 hp).2; omega⟩)
  have he:before.val.card=sched.b_start (p+1)+2 :=
    before.property.reached.card valid (by omega)
  exact (card_le_card hA).trans (by rw [he]; omega)
#print axioms OriginalSegment.before_subset_after
#print axioms prep_support_bound
end
end MultiplicationBudget.RollingFourier.Printed100
