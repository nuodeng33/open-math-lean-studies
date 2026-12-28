import TurnMinimum
import TurnBook

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

open StructureCompetition SupportChoice

/-- Raw test. Select the central branch of each 2 by 2 determinant,
sum the selected roots and check the whole truncation for divisibility.
There is no recurrence or signal condition in this predicate. -/
def ClearsTrace (m : ℕ) (x : Profile r) (q c : ℕ) : Prop :=
  ∃ y : Fin r → Series,
    (∀ i, constantCoeff (y i) = U ∧
      eqn m (freq i) (x.val i) (y i) = 0) ∧
      ∀ k ≤ q, U^k ∣ U^c * coeff k (∑ i, y i)

theorem clearsTrace_iff (hm : 1 ≤ m) (x : Profile r) (q c : ℕ) :
    ClearsTrace m x q c ↔ Fits m x q c := by
  constructor
  · rintro ⟨y,hy,h⟩
    have he : y = fun i => root m (freq i) (x.val i) :=
      funext fun i => Block.unique m _ _ hm (hy i).1 (hy i).2
    rw [he] at h
    exact h
  exact fun h => ⟨_,fun _ => ⟨centered _ _ _,root_eq _ _ _ hm⟩,h⟩

/-- Compare with every other profile at its own actual clearing price.
No closed form for the optimum is built into this response. -/
def within (m e b N : ℕ) (x : Profile r) (i : Fin N) : Prop :=
  ∀ y : Profile r, ∀ c : ℕ, ClearsTrace m y (b+i.val+(m+1)) c →
    ClearsTrace m x (b+i.val+(m+1)) (c+e)

theorem fits_mono (x : Profile r) {q c d : ℕ} (h : Fits m x q c)
    (hcd : c ≤ d) : Fits m x q d := by
  intro k hk
  exact (h k hk).trans (mul_dvd_mul (pow_dvd_pow U hcd) (dvd_refl _))

theorem within_iff {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (x : Profile r) (i : Fin N) :
    within m e b N x i ↔ good (r-1-e) b N x i := by
  let n := b+i.val
  have hn : r ≤ n+1 := by unfold n;omega
  have eq : within m e b N x i ↔ Fits m x (n+(m+1)) (n+2-r+e) := by
    unfold within
    simp only [clearsTrace_iff (show 1 ≤ m by omega)]
    constructor
    · intro h
      obtain ⟨y,hy⟩ := floor_attained hr hm hn
      exact h y _ hy
    intro h y c hy
    exact fits_mono x h (Nat.add_le_add_right (floor_bound hr hm hn y hy) _)
  rw [eq,show n+2-r+e = n+1-(r-1-e) by omega]
  exact save_iff x (by omega) (by omega) (by omega)

theorem signal_continuous (r n : ℕ) : Continuous (fun x : Profile r => signal x n) := by
  unfold signal
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const

theorem closed_within {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (i : Fin N) : IsClosed {x : Profile r | within m e b N x i} := by
  have h : {x : Profile r | within m e b N x i} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ b+i.val), ⋂ (_ : b+i.val < k+(r-1-e)),
        {x : Profile r | signal x k = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,within_iff hr hm hb he,good,Clears]
  rw [h]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (signal_continuous r k) continuous_const

theorem price_cover {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (hN : 0 < N) (hj : 0 < j) :
    Covers (within (r := r) m e b N) j ↔ N ≤ j*(e+1) := by
  have hx : @within r m e b N = @good r (r-1-e) b N := by
    funext x i
    exact propext (within_iff hr hm hb he x i)
  rw [hx,← show r-(r-1-e)=e+1 by omega]
  exact menu_exact (by omega) (by omega) hb hN hj

/-- A continuous presentation cannot lower these incidence-space scores
when its respective strategy family is nonempty. -/
theorem intrinsic_price {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (hN : 0 < N) (hj : 0 < j) :
    Intrinsic (within (r := r) m e b N) j (if N ≤ j*(e+1) then 0 else 1) :=
  intrinsic_of_iff _ hN hj (closed_within hr hm hb he) (price_cover hr hm hb he hN hj)

theorem price_gap {e : ℕ} (hr : 2 ≤ r) (hm : r ≤ m) (hb : r ≤ b+1)
    (he : e < r-1) (hN : e+1 < N) :
    Gamma (rows (axes (within (r := r) m e b N))) (marks N) = 1 := by
  refine axes_gap _ (by omega) ?_ ?_
  · intro i
    obtain ⟨x,hx⟩ := floor_attained (m := m) (n := b+i.val) hr hm (by omega)
    refine ⟨x,?_⟩
    unfold within
    simp only [clearsTrace_iff (show 1 ≤ m by omega)]
    exact fun y c hy => fits_mono _ hx
      ((floor_bound hr hm (by omega) _ hy).trans (Nat.le_add_right c e))
  rw [price_cover hr hm hb he (by omega) Nat.zero_lt_one,Nat.one_mul]
  exact hN.not_ge

end SpectralMenu
end
