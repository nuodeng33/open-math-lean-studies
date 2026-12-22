module

public import StructureCompetition.PencilSelection.PrefixPath

/-!
# Moving a single true mark over a common prefix path

PAIR-OBSTRUCTION.md §6. The marked value includes an arbitrary
old readout. Two such values over the same prefix have a difference
of degree at most twenty, regardless of position or coincidence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def MarkValue (P : Prefix) (p : ℝ[X]) : Prop :=
  ∃ u ∈ P.V, ∃ v ∈ P.V, monicTwelve u ∧ monicTwelve v ∧ p-u*v ∈ P.V

variable {P Q : Prefix} {p q : ℝ[X]}

theorem line_old (hp : p ∈ P.V) (hq : q ∈ Q.V) :
    ∃ z : ℝ → ℝ[X], PathRows z ∧ z 0 = p ∧ z 1 = q ∧
      ∀ t, z t ∈ (prefixLine P Q t).V :=
  line_V P Q p (by dsimp only; rwa [prefixLine_left]) q
    (by dsimp only; rwa [prefixLine_right])

theorem MarkValue.line (hp : MarkValue P p) (hq : MarkValue Q q) :
    ∃ z : ℝ → ℝ[X], PathRows z ∧ z 0 = p ∧ z 1 = q ∧
      ∀ t, MarkValue (prefixLine P Q t) (z t) := by
  obtain ⟨a,ha,b,hb,hm,hn,he⟩ := hp
  obtain ⟨c,hc,d,hd,hr,hs,hf⟩ := hq
  obtain ⟨u,hu,u₀,u₁,hu'⟩ := line_twelve ha hm hc hr
  obtain ⟨v,hv,v₀,v₁,hv'⟩ := line_twelve hb hn hd hs
  obtain ⟨w,hw,w₀,w₁,hw'⟩ := line_old he hf
  refine ⟨_,(hu.mul hv).add hw,?_,?_,?_⟩
  · rw [u₀,v₀,w₀,add_sub_cancel]
  · rw [u₁,v₁,w₁,add_sub_cancel]
  intro t
  exact ⟨u t,(hu' t).1,v t,(hv' t).1,(hu' t).2,(hv' t).2,
    by rw [add_sub_cancel_left]; exact hw' t⟩

theorem MarkValue.square (hp : MarkValue P p) : p ∈ P.V*P.V := by
  obtain ⟨a,ha,b,hb,_,_,he⟩ := hp
  simpa only [sub_add_cancel] using (P.V*P.V).add_mem
    (V_le_V_square P he) (mul_mem_mul ha hb)

theorem MarkValue.monic (hp : MarkValue P p) : p.Monic ∧ p.natDegree = 24 := by
  obtain ⟨a,ha,b,hb,hm,hn,he⟩ := hp
  have hd : (a*b).natDegree = 24 := by rw [hm.1.natDegree_mul hn.1,hm.2,hn.2]
  have ht := (bounded_V P _ he).trans_lt (show 12 < (a*b).natDegree by omega)
  have h := (hm.1.mul hn.1).add_of_left (degree_lt_degree ht)
  have hr := (natDegree_add_eq_left_of_natDegree_lt ht).trans hd
  rw [add_sub_cancel] at h hr
  exact ⟨h,hr⟩

theorem MarkValue.drop (hp : MarkValue P p) (hq : MarkValue P q) :
    (q-p).natDegree ≤ 20 := by
  obtain ⟨a,ha,b,hb,hm,hn,he⟩ := hp
  obtain ⟨c,hc,d,hd,hr,hs,hf⟩ := hq
  have h₁ := monicTwelve_difference hd (T_mem P) hs ⟨monic_T _,degree_T _⟩
  have h₂ : (c*d-a*b).natDegree ≤ 20 := by
    rw [show c*d-a*b = c*(d-P.T)+(c*P.T-a*b) by ring]
    exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hr.2.le h₁)) (lift_drop ha hb hc hm hn hr))
  rw [show q-p = c*d-a*b+((q-c*d)-(p-a*b)) by ring]
  exact (natDegree_add_le ..).trans (max_le h₂
    ((bounded_V P _ (P.V.sub_mem hf he)).trans (by decide)))

theorem genuine_marks : MarkValue genuinePrefix genuineF ∧
    MarkValue genuinePrefix (genuineF+genuineG) := by
  have ht := T_mem genuinePrefix
  have hm : monicTwelve genuinePrefix.T := ⟨monic_T _,degree_T _⟩
  have hr : genuineR ∈ genuinePrefix.U :=
    genuinePrefix.U.add_mem (genuinePrefix.U.add_mem
      (genuinePrefix.U.add_mem (H_mem _) (early_le_U _ (L_mem _))) (early_le_U _ early_X2))
      (early_le_U _ early_X)
  obtain ⟨hu,hn⟩ := twelve_input genuinePrefix hr
  exact ⟨⟨_,ht,_,ht,hm,hm,by rw [genuineF,pow_two,sub_self]; exact Submodule.zero_mem _⟩,
    ⟨_,ht,_,hu,hm,hn,by
      rw [genuineF,pow_two,genuineG,mul_add,sub_self]; exact Submodule.zero_mem _⟩⟩

end
end StructureCompetition.PencilSelection
