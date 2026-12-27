module
public import HundredStageTable
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)

def SourceSizeOK (p:ℕ) (A:Finset ℕ) : Prop :=
  sched.L p*origK (n:=n)/2≤(A.card:ℝ) ∧ (A.card:ℝ)≤2*sched.L p*origK (n:=n)

def SourceBeforeOK (before:Finset ℕ) (A:Finset ℕ) (M:ℕ) : Prop :=
  A⊆before ∧ ∀ z∈A,0<z ∧ z≤M

def ActualDth (before:Finset ℕ) (M:ℕ) : Prop :=
  0<M ∧ (before.filter (fun a=>M<a)).card<sched.D ∧ sched.D≤(before.filter (fun a=>M≤a)).card

/-- Adaptive selection means each source can be supplied after seeing the
true current state and earlier source sets. At the last preparation the
original source-total lower bound must hold. No predetermined source sets
or global cost/schedule partition is assumed. -/
def OriginalSourcePolicy : Prop :=
  ∀ p (_hp:p∈Icc 1 sched.g) (before:Reach P (sched.b_start (p+1))) M (G:ℕ→Finset ℕ),
    ActualDth sched before.val M →
    (∀ i∈Icc 1 (p-1),SourceSizeOK sched i (G i) ∧ SourceBeforeOK before.val (G i) M) →
    (↑(Icc 1 (p-1)):Set ℕ).PairwiseDisjoint G →
    ∃ A:Finset ℕ,0<A.card ∧ SourceSizeOK sched p A ∧ SourceBeforeOK before.val A M ∧
      (∀ i∈Icc 1 (p-1),Disjoint (G i) A) ∧
      (p=sched.g→(n:ℝ)/2≤((sourceUnionOne (p-1) G ∪ A).card:ℝ))

/-- Actual accumulated prefix of preparations, with coherent real replays
and the same actual retained law at its end. -/
structure AdaptivePrefix
    (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (first:Reach P (sched.b_start 2)) (k:ℕ) where
  hk : 1≤k
  hkg : k≤sched.g
  tbl : StageTable valid sched k
  coherent : StageTable.coherent valid hp_cut sched chron hkg tbl
  first_eq : (tbl 1 (mem_Icc.2 ⟨le_rfl,hk⟩)).before=first
  G : ℕ→Finset ℕ
  M : ℕ
  Mpos : 0<M
  hM : sched.D≤(((tbl k (mem_Icc.2 ⟨hk,le_rfl⟩)).after valid hp_cut sched).val.filter (fun a=>M≤a)).card
  sourceSize : ∀ p∈Icc 1 k,0<(G p).card ∧ SourceSizeOK sched p (G p)
  sourceStart : ∀ p (hp:p∈Icc 1 k), ∃ M0,
    ActualDth sched (tbl p hp).before.val M0 ∧ SourceBeforeOK (tbl p hp).before.val (G p) M0
  sourceCurrent : ∀ p∈Icc 1 k,
    SourceBeforeOK ((tbl k (mem_Icc.2 ⟨hk,le_rfl⟩)).after valid hp_cut sched).val (G p) M
  disjoint : (↑(Icc 1 k):Set ℕ).PairwiseDisjoint G
  fullUnion : k=sched.g→(n:ℝ)/2≤((sourceUnionOne k G).card:ℝ)
  law : Law
  r : RetainedLevel law
  trace : PreparationTrace (originalMixtures G) sched.d k r.out
  card : Fintype.card r.out.A=poolSize (origK (n:=n)) (sched.L k) (prepLevels sched.d k)
  support : ∀ a,∃ x:ℕ,r.out.x a=(x:ℤ) ∧
    x∈((tbl k (mem_Icc.2 ⟨hk,le_rfl⟩)).after valid hp_cut sched).val ∧ 0<x ∧ x≤M
  small : ∀ U:Finset ℤ,U.card<sched.D→setMass r.out.w r.out.x U≤
    16*((U.card:ℝ)+(canonB0 (origK (n:=n)) (sched.L k):ℝ))/(poolSize (origK (n:=n)) (sched.L k) (prepLevels sched.d k):ℝ)
  atom : ∀ z:ℤ,OriginalOuter.atom r.out.w r.out.x z≤
    (canonBMult (2*poolSize (origK (n:=n)) (sched.L k) (prepLevels sched.d k)):ℝ)/
       (poolSize (origK (n:=n)) (sched.L k) (prepLevels sched.d k):ℝ)
  pair : ∀ z:ℤ,OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z≤
      2*(1.01:ℝ)^(prepLevels sched.d k)/(sched.L k*origK (n:=n))
  rows : ∀ h:ℕ,96≤2*h→∀ tr∈trace.taggedRows h,
     tr.prep∈Icc 1 k ∧ tr.level∈Icc 1 (prepLevels sched.d tr.prep) ∧
     originalTagOK sched (StageTable.rows valid sched tbl) tr

include valid in
theorem initial_actual_dth {i : ℕ} (before : Reach P i) (hi : i ≤ n) (hDi : sched.D ≤ i) :
    ∃ M,ActualDth sched before.val M := by
  have hD_pos : 0<sched.D:=by rw [sched.hD_eq]; omega
  have hcard := before.property.reached.card valid hi
  have hsplit:=Finset.card_filter_add_card_filter_not (s:=before.val) (fun a=>0<a)
  have hzero : (before.val.filter (fun a=>¬0<a)).card≤1 :=
    Finset.card_le_one.2 (fun a ha b hb=>by rw [mem_filter] at ha hb; omega)
  have hpos : sched.D≤(before.val.filter (fun a=>0<a)).card:=by omega
  obtain ⟨M,hMpos,hfew,hmany⟩:=exists_dth_largest_pos before.val sched.D hD_pos hpos
  exact ⟨M,hMpos,hfew,hmany⟩
#print axioms initial_actual_dth
end
end MultiplicationBudget.RollingFourier.Printed100
