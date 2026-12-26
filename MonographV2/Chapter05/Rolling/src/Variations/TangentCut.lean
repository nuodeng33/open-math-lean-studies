module

public import Variations.Forced

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n k l r c : ℕ}
  {P : Route K} {S : Directions K} {p : K[X]} {V : Space K}

lemma factor_response (f : Diff K →ₗ[K] K[X]) (S : Directions K) (hs : Route.finite S)
    (h : ∀ d ∈ S, f d ∈ V) :
    ∃ E : Space K, Bound E (Route.codim S) ∧ ∀ d, f d ∈ V ⊔ E := by
  unfold Route.finite at hs
  obtain ⟨g,hg⟩ := S.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  refine ⟨(f.comp g).range,⟨inferInstance,(f.comp g).finrank_range_le⟩,?_⟩
  intro d
  have mem : d-g (S.mkQ d) ∈ S := by
    apply S.ker_mkQ.le
    rw [LinearMap.mem_ker,map_sub]
    change S.mkQ d - S.mkQ (g (S.mkQ d)) = 0
    exact sub_eq_zero.mpr (LinearMap.congr_fun hg (S.mkQ d)).symm
  exact Submodule.mem_sup.mpr ⟨_,h _ mem,_,⟨S.mkQ d,rfl⟩,by
    rw [map_sub,LinearMap.comp_apply,sub_add_cancel]⟩

namespace Route

def charges (P : Route K) (k : ℕ) := ∑ i ∈ Finset.range k, P.loss ⊤ i

lemma Valid.sweep (h : P.Valid b n) (hkl : k+l ≤ n) (hit : p ∈ P.V (k+l)) :
    Sweep l (P.V k) p := by
  suffices ∀ t : ℕ, Sweep t (P.V (k+l)) p → Sweep (t+l) (P.V k) p by
    simpa using this 0 (finish hit)
  clear hit
  induction l with
  | zero => exact fun _ x => x
  | succ l ih =>
    intro t st
    have gate := h.gate (k+l) hkl
    rw [Nat.add_succ,gate.next] at st
    rw [show t+(l+1) = t+1+l by omega]
    exact ih (by omega) (t+1) (pull_gate gate.left gate.right st)

theorem Valid.cut (h : P.Valid b (k+l)) (hit : p ∈ P.V (k+l)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val)) :
    ∃ U E, Cut k l r (P.charges k) (P.V k) U E := by
  obtain ⟨R,v,hv,E,he,rem⟩ := (h.sweep (k := k) le_rfl hit).data
  let U := span K (Set.range R)
  have hU : Bound U (2*l+1) := (columns R).weaken (by simp)
  have hk : k ≤ k+l := by omega
  obtain ⟨finite,eq⟩ := h.total hk top_finite
  rw [top_rank,zero_add] at eq
  have resp (d : Diff K) (fix : d ∈ P.freeze ⊤ k) : responseMap R v d ∈ P.V k * U := by
    change ∑ i, R i * vary d (v i) ∈ P.V k * U
    apply Submodule.sum_mem
    intro i _
    exact mul_mem_mul_rev (h.preserve hk fix (hv i)) (subset_span (Set.mem_range_self _))
  obtain ⟨F,hF,hf⟩ := factor_response (responseMap R v) _ finite resp
  have hrest := hF.sup he
  refine ⟨U,F ⊔ E,history_bound (h.history hk),hU,hrest.finite,?_,?_⟩
  · unfold charges
    have := hrest.le
    omega
  intro q hq
  obtain ⟨d,rfl⟩ := tangent_surjective hd hi (mem_low.mp hq)
  rw [←sup_assoc]
  exact Submodule.mem_sup.mpr ⟨_,hf d,_,rem d,by change response R v d + _ = _;abel⟩

theorem Valid.charges_le (h : P.Valid b n) (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val)) :
    r + P.charges n ≤ totalCost n := by
  obtain ⟨U,E,cut⟩ := h.cut (k := n) (l := 0) hit hd hi
  have bound := cut.reverse_size
  simp only [Nat.add_zero] at bound
  have le := Nat.mul_le_mul_left (n+2) cut.right.le
  omega

end Route

end
end MultiplicationBudget.Variations
