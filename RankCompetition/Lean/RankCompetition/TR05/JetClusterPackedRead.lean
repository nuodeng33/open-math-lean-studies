module

public import RankCompetition.TR05.JetClusterPackedData

/-!
Decode the sender and receiver loads for the cluster plan.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

open Batches

namespace Sheet
variable (s : Sheet) (hp : 0 < s.rows)

def batch (t : Fin s.items) : Batch (Fin s.rows) :=
  ⟨⟨s.src t, Nat.mod_lt _ hp⟩,⟨s.dst t, Nat.mod_lt _ hp⟩,s.len t,s.copies t⟩

theorem unpack (h : Twin.Check.each s.links s.rows = true) (i : Fin s.rows) :
    s.f (s.g i) = i ∧ s.g (s.f i) = i ∧ s.f i ≠ i := by
  have he := Twin.Check.all h i i.isLt
  simp only [links,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

def perm (h : Twin.Check.each s.links s.rows = true) : Equiv.Perm (Fin s.rows) where
  toFun i := ⟨s.f i,Nat.mod_lt _ hp⟩
  invFun i := ⟨s.g i,Nat.mod_lt _ hp⟩
  left_inv i := Fin.ext (s.unpack h i).2.1
  right_inv i := Fin.ext (s.unpack h i).1

theorem outgoing (hv : Twin.Check.total s.mass s.items < 65536)
    (hw : Twin.Check.total s.sq s.items < 65536) (i : Fin s.rows) :
    fromRow (s.batch hp) i Batch.n = s.size i ∧
    fromRow (s.batch hp) i (fun z => z.n^2) = s.charge i := by
  rw [size,charge,amount _ _ hv,amount _ _ hw]
  constructor
  all_goals
    refine sum_congr rfl fun t _ => ?_
    simp only [batch,Fin.ext_iff,mass,sq]

theorem incoming (hv : Twin.Check.total s.mass s.items < 65536)
    (hw : Twin.Check.total s.sq s.items < 65536) (i : Fin s.rows) :
    toRow (s.batch hp) i Batch.n = s.width i ∧
    toRow (s.batch hp) i (fun z => (z.n-1)^2) = s.fee i := by
  have h₁ : Twin.Check.total s.inbound s.items < 65536 := by
    refine lt_of_le_of_lt (bounded (fun t => ?_) _) hv
    unfold inbound;split <;> simp
  have h₂ : Twin.Check.total s.loss s.items < 65536 :=
    lt_of_le_of_lt (bounded (fun _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.sub_le _ 1) 2)) _) hw
  rw [width,fee,amount _ _ h₁,amount _ _ h₂]
  constructor
  · refine sum_congr rfl fun t _ => ?_
    simp only [batch,Fin.ext_iff,inbound,mass]
    by_cases ht : 1 < s.len t <;> simp [ht]
  refine sum_congr rfl fun t _ => ?_
  simp only [batch,Fin.ext_iff,loss]
  by_cases ht : 1 < s.len t
  · simp [ht]
  simp [ht,show s.len t-1=0 by omega]

end Sheet

end RankCompetition.TR05.Jet.Cluster.Packed
