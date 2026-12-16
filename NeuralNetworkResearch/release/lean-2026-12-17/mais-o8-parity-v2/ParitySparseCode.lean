import ParityHistCodes
/-! Unequal-neutral exits, projection note §4. Only kernel-checked finite
coding and ordinary Haar change of variables; no stationarity assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open History Filter Set Finset
open scoped Classical Topology

variable {n : ℕ}
def edits (w : Fin n → Bool) (i : Fin n) : Option Bool :=
  if h : 0 < i.val then
    if w i = w ⟨i.val-1,by omega⟩ then none else some (w i)
  else some (w i)

theorem edits_injective : Function.Injective (@edits n) := by
  intro u v h
  funext i
  have aux (k : ℕ) (hk : k < n) : u ⟨k,hk⟩ = v ⟨k,hk⟩ := by
    induction k with
    | zero => simpa [edits] using congrFun h ⟨0,hk⟩
    | succ k ih =>
      have p := congrFun h ⟨k+1,hk⟩
      simp only [edits,Nat.succ_pos,dif_pos,Nat.add_sub_cancel,ih (by omega)] at p
      split at p <;> split at p <;> simp at * <;> grind
  exact aux i i.isLt

def small (n j : ℕ) : Finset (Fin n → Bool) :=
  univ.filter (fun w => (marks (edits w)).card ≤ j)

def Rare (s : ℕ → Bool) : Prop := ∀ K : ℕ, 0 < K →
  ∀ᶠ n : ℕ in atTop, (fun i : Fin (K*n) => s i.val) ∈ small (K*n) n

theorem entropy {E : ℝ} (hE : 1 < E) :
    ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, ((small (K*j) j).card:ℝ) ≤ E^(K*j) := by
  obtain ⟨r,k,N,hr,hk,hN,_,hh⟩ := choose_sparse_code hE (Fintype.card Bool) (fun _ => 0) 1
  simp only [one_mul,zero_add] at hh
  refine ⟨k*N,Nat.mul_pos hk hN,fun j => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he := few_codes (J:=j) hr (small (k*N*j) j) edits edits_injective.injOn
    (fun w hw => (mem_filter.mp hw).2)
  apply le_of_mul_le_mul_right _ (pow_pos hr0 (k*N*j))
  apply he.trans
  have hp := pow_le_pow_left₀ (by positivity) hh j
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at hp
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (Nat.le_mul_of_pos_left j hN)) (by positivity)).trans hp

#print axioms entropy
end MAIS.CoinLine.Parity.Sparse
