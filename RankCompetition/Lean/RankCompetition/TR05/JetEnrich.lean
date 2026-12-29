module

public import RankCompetition.TR05.JetCenter

/-!
Extend any independent family of ordinary tangent spaces by arbitrarily long value lists and external radial lists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [Fintype K] [Fintype Q] [Fintype I] [DecidableEq K]
    (H : Chart K Q) (S : Finset I)

/-- The expected number of independent columns is one tangent space at
each active point, two of whose columns already occur in the value list. -/
theorem enriched (l b : I → ℕ) (hlen : ∀ i ∈ S, 2 ≤ l i) (hb : ∀ i, l i ≤ b i)
    (h : Ordinary H S.card) {z : ℕ}
    (hz : z + 2*S.card = S.card * (1 + Fintype.card K) + ∑ i, l i)
    (hc : z ≤ Fintype.card Q) :
    General (fun x => z ≤ finrank ℝ (pool H (activeDepth S) l (unpack b x))) := by
  let r i := 2*activeDepth S i
  have hr (i) : r i ≤ l i := by
    by_cases he : i ∈ S
    · simpa [r,activeDepth,he] using hlen i he
    simp [r,activeDepth,he]
  have hs : ∑ i, r i = 2*S.card := by
    simp [r,activeDepth,mul_comm]
  let m i := l i - r i
  have he : (fun i => r i + m i) = l := funext fun i => Nat.add_sub_of_le (hr i)
  have hd : S.card * (1 + Fintype.card K) + ∑ i, m i = z := by
    have hh : (∑ i, r i) + ∑ i, m i = ∑ i, l i := by rw [← sum_add_distrib,he]
    omega
  obtain ⟨p,hp⟩ := active_base H S h
  obtain ⟨f,hf⟩ := joint_gain H (activeDepth S) r (fun _ => le_rfl) p hp m
    (hd.le.trans hc)
  rw [he,hd] at hf
  exact generic_pool H (activeDepth S) l b
    (fun i => le_trans (show activeDepth S i ≤ 2 * activeDepth S i by omega)
      ((hr i).trans (hb i))) hb f hf

end RankCompetition.TR05.Jet
