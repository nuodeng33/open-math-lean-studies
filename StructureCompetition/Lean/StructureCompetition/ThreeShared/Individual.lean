module

public import StructureCompetition.ThreeShared.Joint

/-! Evaluate a single member of the nested target by using the last product for both the Horner term and the correction. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

def tailSpace : ℕ → Reg
  | 0 => ℝ ∙ G
  | i+1 => augment (tailSpace i) (G*H^(i+1))

lemma next_term (k : ℕ) : G*H^k ∈ tailSpace k := by
  cases k
  · rw [tailSpace,pow_zero,mul_one]
    exact mem_span_singleton_self _
  · exact new_mem _ _

lemma peel_tail {k : ℕ} {q : ℝ[X]} (hq : q ∈ tailSpace (k+1)) :
    ∃ z ∈ tailSpace k, ∃ b : ℝ, q = z*H + b • G := by
  induction k generalizing q with
  | zero =>
    obtain ⟨p,hp,a,rfl⟩ := mem_augment.mp hq
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hp
    refine ⟨a • G,mem_span_singleton.mpr ⟨a,rfl⟩,b,?_⟩
    rw [pow_one,smul_mul_assoc,add_comm]
  | succ k ih =>
    obtain ⟨p,hp,a,rfl⟩ := mem_augment.mp hq
    obtain ⟨z,hz,b,rfl⟩ := ih hp
    refine ⟨z+a • (G*H^(k+1)),(tailSpace (k+1)).add_mem (old_mem hz)
      ((tailSpace (k+1)).smul_mem _ (next_term _)),b,?_⟩
    rw [pow_succ _ (k+1)]
    algebra

theorem split_target {k : ℕ} {p : ℝ[X]} (hp : p ∈ tower (k+1)) :
    ∃ w ∈ W, ∃ q ∈ tailSpace k, p = w + T*q := by
  induction k generalizing p with
  | zero =>
    obtain ⟨w,hw,a,rfl⟩ := mem_augment.mp hp
    refine ⟨w,hw,a • G,mem_span_singleton.mpr ⟨a,rfl⟩,?_⟩
    rw [extra,pow_zero,mul_one,mul_smul_comm,mul_comm T G]
  | succ k ih =>
    obtain ⟨w,hw,a,rfl⟩ := mem_augment.mp hp
    obtain ⟨u,hu,q,hq,rfl⟩ := ih hw
    refine ⟨u,hu,q+a • (G*H^(k+1)),(tailSpace (k+1)).add_mem (old_mem hq)
      ((tailSpace (k+1)).smul_mem _ (next_term _)),?_⟩
    rw [extra]
    algebra

theorem horner {k : ℕ} {q : ℝ[X]} (hq : q ∈ tailSpace k) :
    ∃ S, Program initial (6+k) S ∧ sixSpace ≤ S ∧ q ∈ S := by
  induction k generalizing q with
  | zero =>
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hq
    exact ⟨sixSpace,six,le_rfl,sixSpace.smul_mem a G_six⟩
  | succ k ih =>
    obtain ⟨z,hz,b,rfl⟩ := peel_tail hq
    obtain ⟨S,hS,hs,hin⟩ := ih hz
    exact ⟨_,hS.gate hin (hs (into_six mem_H)),hs.trans le_sup_left,
      Submodule.add_mem _ (new_mem _ _) (old_mem (S.smul_mem b (hs G_six)))⟩

theorem final_gate {k : ℕ} {p : ℝ[X]} (hp : p ∈ tower (k+1)) :
    ∃ S, Program initial (6+(k+1)) S ∧ sixSpace ≤ S ∧ p ∈ S := by
  obtain ⟨w,hw,q,hq,rfl⟩ := split_target hp
  obtain ⟨v,hv,a,b,rfl⟩ := (mem_base_iff w).mp hw
  obtain ⟨S,hS,hs,hin⟩ := horner hq
  have hf := S.add_mem hin (S.smul_mem a (hs (into_six free_mem)))
  have hlast := hS.gate (hs (into_six mem_T)) hf
  refine ⟨_,hlast,hs.trans le_sup_left,?_⟩
  have iden : v + b • G + a • A + T*q =
      v + b • G + (a/4) • (correction-X^2) + T*(q + a • freePart) := by
    rw [extract_A]
    algebra
  rw [iden]
  exact Submodule.add_mem _ (old_mem (S.add_mem
    (S.add_mem (hs (into_six hv)) (S.smul_mem b (hs G_six)))
    (S.smul_mem _ (hs (sixSpace.sub_mem (new_mem _ _) (into_six mem_X2)))))) (new_mem _ _)

theorem individual_tower {k : ℕ} {p : ℝ[X]} (hp : p ∈ tower k) :
    ∃ S, Program initial (6+k) S ∧ V ≤ S ∧ p ∈ S := by
  cases k with
  | zero => exact individual_W p hp
  | succ k =>
    obtain ⟨S,hS,hv,hs⟩ := final_gate hp
    exact ⟨S,hS,into_six.trans hv,hs⟩

theorem individual {m : ℕ} (hm : 6 ≤ m) (p : ℝ[X]) (hp : p ∈ targets m) :
    ∃ S, Program initial m S ∧ V ≤ S ∧ p ∈ S := by
  obtain ⟨S,hS,hv,hs⟩ := individual_tower (k := m-6) hp
  rw [Nat.add_sub_of_le hm] at hS
  exact ⟨S,hS,hv,hs⟩

end

end StructureCompetition.ThreeShared
