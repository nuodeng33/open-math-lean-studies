module

public import LogRank.MaxPencil
public import LogRank.SparseStable

/-!
Greedy exact saturation by real linear combinations. Start with any
prescribed directions. Each new multiplier reduces the remaining
dimension by a definite proportion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductGrowth

open Submodule
variable {X : Type} [Fintype X] {V U S W : Space X} {K n : ℕ}

theorem best_direction (V A S : Space X) :
    ∃ u ∈ V, ∀ v ∈ V, dim (A ⊔ scaledSpace v S) ≤ dim (A ⊔ scaledSpace u S) := by
  classical
  let P (j : ℕ) := ∃ u ∈ V, dim (A ⊔ scaledSpace u S) = j
  have hh (u : X → ℝ) : dim (A ⊔ scaledSpace u S) ≤ Fintype.card X := by
    apply (Submodule.finrank_le _).trans
    rw [Module.finrank_pi]
  have he : P (dim (A ⊔ scaledSpace 0 S)) := ⟨0,V.zero_mem,rfl⟩
  obtain ⟨u,hu,hu'⟩ := Nat.findGreatest_spec (hh _) he
  exact ⟨u,hu,fun v hv => (Nat.le_findGreatest (hh _) (show P (dim (A ⊔ scaledSpace v S))
    from ⟨v,hv,rfl⟩)).trans_eq hu'.symm⟩

def missing (V S W : Space X) := dim (V*S) - dim (W*S)

theorem Minimal.next (hs : Minimal V S K) (hw : W ≤ V) :
    ∃ W' : Space X, W ≤ W' ∧ W' ≤ V ∧ dim W' ≤ dim W + 1 ∧
      (K+1)*missing V S W' ≤ K*missing V S W := by
  let A := W*S
  obtain ⟨u,hu,hmax⟩ := best_direction V A S
  let L := span ℝ {u}
  let W' := W ⊔ L
  have hv : W' ≤ V := sup_le hw ((span_singleton_le_iff_mem u V).mpr hu)
  have hd : dim L ≤ 1 := by
    unfold dim L
    simpa using finrank_span_le_card (R := ℝ) ({u} : Set (X → ℝ))
  refine ⟨W',le_sup_left,hv,(dim_sup _ _).trans (Nat.add_le_add_left hd _),?_⟩
  let J := S ⊓ A.comap (LinearMap.mulLeft ℝ u)
  let B := A ⊔ scaledSpace u S
  have hm : dim (V*J) ≤ dim B := mono (maximal_pencil hu hmax)
  have ht : dim B + dim J = dim A + dim S := increment A S (LinearMap.mulLeft ℝ u)
  have hb : B ≤ W'*S := by
    unfold W'
    rw [Submodule.sup_mul]
    exact sup_le_sup le_rfl (scaled_in (Submodule.subset_span (Set.mem_singleton u)))
  have hk : dim (V*S) + K * dim J ≤ dim B + K * dim S :=
    (hs J inf_le_left).trans (Nat.add_le_add_right hm _)
  have hc : K * dim B + K * dim J = K * dim (W*S) + K * dim S := by
    rw [← Nat.mul_add,← Nat.mul_add]
    exact congrArg (K * ·) ht
  have hg : dim (W'*S) ≤ dim (V*S) := mono (prod_le hv le_rfl)
  have h₀ : dim (W*S) ≤ dim (V*S) := mono (prod_le hw le_rfl)
  have hi := mono hb
  have h₁ := Nat.mul_le_mul_left K hi
  have h₂ := Nat.mul_le_mul_left K hg
  have h₃ := Nat.mul_le_mul_left K h₀
  unfold missing
  rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_sub]
  omega

theorem Minimal.steps (hs : Minimal V S K) (hw : W ≤ V) (n : ℕ) :
    ∃ U : Space X, W ≤ U ∧ U ≤ V ∧ dim U ≤ dim W + n ∧
      (K+1)^n * missing V S U ≤ K^n * missing V S W := by
  induction n with
  | zero => exact ⟨W,le_rfl,hw,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨U,hl,hv,hd,hm⟩ := ih
    obtain ⟨Z,hz,hz',he,hh⟩ := hs.next hv
    refine ⟨Z,hl.trans hz,hz',by omega,?_⟩
    calc
      _ = (K+1)^n * ((K+1)*missing V S Z) := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ (K+1)^n * (K*missing V S U) := Nat.mul_le_mul_left _ hh
      _ = K*((K+1)^n * missing V S U) := Nat.mul_left_comm _ _ _
      _ ≤ K*(K^n*missing V S W) := Nat.mul_le_mul_left _ hm
      _ = _ := by rw [pow_succ',Nat.mul_assoc]

theorem Minimal.fill (hs : Minimal V S K) (hw : W ≤ V) (hk : 0 < K)
    (hsmall : missing V S W < 2^n) :
    ∃ U : Space X, W ≤ U ∧ U ≤ V ∧ dim U ≤ dim W + K*n ∧ U*S = V*S := by
  obtain ⟨U,hl,hv,hd,hm⟩ := hs.steps hw (K*n)
  have hx : 2*K^K ≤ (K+1)^K := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have h := Sparse.binomial_gain K 1 K
    rw [Nat.mul_one,← two_mul,Nat.mul_comm 2 K,Nat.mul_assoc] at h
    exact h
  have he : 2^n*K^(K*n) ≤ (K+1)^(K*n) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left hx n
  have hz : missing V S U = 0 := by
    by_contra! h
    have ha := (he.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))).trans hm
    rw [Nat.mul_comm (2^n)] at ha
    exact hsmall.not_ge (Nat.le_of_mul_le_mul_left ha (pow_pos hk _))
  exact ⟨U,hl,hv,hd,Submodule.eq_of_le_of_finrank_le (prod_le hv le_rfl)
    (Nat.sub_eq_zero_iff_le.mp hz)⟩

omit [Fintype X] in
/-- Exact equality persists at all powers. This uses commutativity
and associativity, with no cancellation or division. -/
theorem same_powers (he : U*S = V*S) (d : ℕ) : U^d*S = V^d*S := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc,ih,mul_left_comm,he,← mul_assoc,← pow_succ]

theorem short_saturation (hp : 0 < dim S) (hk : 0 < K) (hh : dim (V*S) ≤ K*dim S)
    (hn : dim (V*S) < 2^n) :
    ∃ T ≤ S, 0 < dim T ∧ ∃ W ≤ V, dim W ≤ K*n ∧ ∀ d : ℕ, W^d*T = V^d*T := by
  obtain ⟨T,ht,ht',hm⟩ := minimize V S hp hh
  have hx : missing V T ⊥ < 2^n :=
    ((Nat.sub_le _ _).trans (mono (prod_le le_rfl ht))).trans_lt hn
  obtain ⟨W,_,hw,hd,he⟩ := hm.fill bot_le hk hx
  rw [dim_bot,zero_add] at hd
  exact ⟨T,ht,ht',W,hw,hd,same_powers he⟩

end LogRank.ProductGrowth
