module
public import HundredDynamicStage
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)

abbrev StageTable (k:ℕ) := ∀ i, i∈Icc 1 k→OriginalSegment valid sched i

namespace StageTable

def singleton (first:OriginalSegment valid sched 1) : StageTable valid sched 1 :=
 fun i hi=> by
   have he : i=1 := by have := mem_Icc.1 hi; omega
   subst i
   exact first

def extend {k:ℕ} (old:StageTable valid sched k) (new:OriginalSegment valid sched (k+1)) :
    StageTable valid sched (k+1) :=
 fun i hi=>if h:i∈Icc 1 k then old i h else
    by have he:i=k+1:=by have:=mem_Icc.1 hi; rw [mem_Icc] at h; omega
       subst i; exact new

theorem extend_old {k:ℕ} (old:StageTable valid sched k) (new:OriginalSegment valid sched (k+1))
    (i:ℕ) (hi:i∈Icc 1 k) (hi':i∈Icc 1 (k+1)) :
    extend valid sched old new i hi'=old i hi := by
  simp [extend,hi]

theorem extend_last {k:ℕ} (old:StageTable valid sched k) (new:OriginalSegment valid sched (k+1))
    (hi:k+1∈Icc 1 (k+1)) :
    extend valid sched old new (k+1) hi=new := by
  simp [extend]

def pos {k:ℕ} (tbl:StageTable valid sched k) (p j:ℕ) : Finset ℕ :=
  if hp:p∈Icc 1 k then (tbl p hp).pos j else ∅

def rows {k:ℕ} (tbl:StageTable valid sched k) (p j:ℕ) : ℝ :=
  if hp:p∈Icc 1 k then (tbl p hp).Rrows j else 0

def loss {k:ℕ} (tbl:StageTable valid sched k) (p:ℕ) : ℝ :=
  if hp:p∈Icc 1 k then (tbl p hp).ordinaryLoss valid sched else 0

lemma rows_extend_old {k:ℕ} (old:StageTable valid sched k) (new:OriginalSegment valid sched (k+1))
    {i:ℕ} (hi:i∈Icc 1 k) (j:ℕ) :
    rows valid sched (extend valid sched old new) i j=rows valid sched old i j := by
  have hi':i∈Icc 1 (k+1):=mem_Icc.2 ⟨(mem_Icc.1 hi).1,by have:=(mem_Icc.1 hi).2; omega⟩
  simp [rows,hi,hi',extend_old _ _ _ _ _ hi hi']

lemma rows_extend_last {k:ℕ} (old:StageTable valid sched k) (new:OriginalSegment valid sched (k+1)) (j:ℕ) :
    rows valid sched (extend valid sched old new) (k+1) j=new.Rrows j := by
  simp [rows,extend_last]

/-- A truthful chain of preparations: the start of the next segment is
exactly the ordinary replay of the gap after the actual preceding segment.
The preceding state's index need not start at zero. -/
def coherent (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    {k:ℕ} (hk:k≤sched.g) (tbl:StageTable valid sched k) : Prop :=
  ∀ (i:ℕ) (hi:i∈Icc 1 k) (hi':i+1∈Icc 1 k),
    let beforeNext:=(tbl (i+1) hi').before
    let prev:= (tbl i hi).after valid hp_cut sched
    let gap:=sched.b_start (i+2)-sched.b_end (i+1)
    let hnext:=sched.hb_range (i+2) (mem_Icc.2 ⟨by omega,by have:=(mem_Icc.1 hi').2; omega⟩)
    let hmono:=chron i (mem_Icc.1 hi).1 (by have:=(mem_Icc.1 hi').2; omega)
    beforeNext.val=(replayOrd valid prev gap (by omega)).val

lemma singleton_coherent (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    (hk:1≤sched.g) (first:OriginalSegment valid sched 1) :
    coherent valid hp_cut sched chron hk (singleton valid sched first) := by
  intro i hi hi'
  have := mem_Icc.1 hi
  have := mem_Icc.1 hi'
  omega

lemma extend_coherent (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
    {k:ℕ} (hk:1≤k) (hk':k+1≤sched.g) (old:StageTable valid sched k)
    (new:OriginalSegment valid sched (k+1))
    (hcoh:coherent valid hp_cut sched chron (by omega) old)
    (hnew:let prev:=(old k (mem_Icc.2 ⟨hk,le_rfl⟩)).after valid hp_cut sched
          let gap:=sched.b_start (k+2)-sched.b_end (k+1)
          let hnext:=sched.hb_range (k+2) (mem_Icc.2 ⟨by omega,by omega⟩)
          let hmono:=chron k hk (by omega)
          new.before.val=(replayOrd valid prev gap (by omega)).val) :
    coherent valid hp_cut sched chron hk' (extend valid sched old new) := by
  intro i hi hi'
  have hile: i≤k:=by have:=(mem_Icc.1 hi').2; omega
  have hio:i∈Icc 1 k:=mem_Icc.2 ⟨(mem_Icc.1 hi).1,hile⟩
  by_cases he:i=k
  · subst i
    dsimp only
    rw [extend_old valid sched old new k hio hi,extend_last valid sched old new hi']
    exact hnew
  · have hio':i+1∈Icc 1 k:=mem_Icc.2 ⟨(mem_Icc.1 hi').1,by omega⟩
    dsimp only
    rw [extend_old valid sched old new i hio hi,extend_old valid sched old new (i+1) hio' hi']
    exact hcoh i hio hio'

#print axioms StageTable.extend_coherent
end StageTable
end
end MultiplicationBudget.RollingFourier.Printed100
