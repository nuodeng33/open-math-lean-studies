import CutExact

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

variable [DecidableEq ι]

def delayed (j : ι) (d : ℕ) (i : ι) (n : ℕ) : Phase :=
  (2:ℕ)^d • request j i n

omit [Fintype ι] in
theorem delayPath (j : ι) (d : ℕ) (i : ι) : Chain (delayed j d i) := by
  have h := requestGood i j
  constructor
  · change (2:ℕ) • ((2:ℕ)^d • request j i 0) = 0
    rw [smul_comm,h.first,smul_zero]
  · intro n
    unfold delayed
    rw [smul_comm,h.step]

theorem sumDelay (j : ι) (d n : ℕ) :
    ∑ i, delayed j d i n = (2:ℕ)^d • unitPath n := by
  unfold delayed
  rw [←Finset.smul_sum]
  simp [request]

theorem firstDelay (j : ι) (d : ℕ) : ∑ i, delayed j d i d = half := by
  rw [sumDelay,unwind unitChain,starts]

theorem beforeDelay (j : ι) {d n : ℕ} (hn : n < d) : ∑ i, delayed j d i n = 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [sumDelay,hr, show Nat.succ n = n+1 from rfl,add_comm (n+1),pow_add,
    mul_smul,killed unitChain,smul_zero]

theorem sumBeforeDelay (j : ι) (d : ℕ) :
    SumBefore P t (delayed j d) ↔ ¬P ∨ t ≤ d := by
  refine ⟨fun h => or_iff_not_imp_left.mpr fun hnn => ?_,?_⟩
  · by_contra! hd
    exact half_ne ((firstDelay j d).symm.trans (h (not_not.mp hnn) _ hd))
  · rintro (h|h) hp n hn
    · exact (h hp).elim
    · exact beforeDelay j (hn.trans_le h)

theorem delayTest (h : Cap P t x) (j : ι) (d : ℕ) :
    (∃ f : G →+ Phase, ∀ i n, f (x i n) = delayed j d i n) ↔ ¬P ∨ t ≤ d := by
  rw [cap_iff h (delayPath j d),sumBeforeDelay]

theorem delayCost (h : Cap P t x) (j : ι) (d : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (delayed j d i n)) ↔
        (¬P ∨ t ≤ d) ∨ 1/2 ≤ r := by
  rw [binaryFit h.chains (delayPath j d) hr,delayTest h]

theorem delayAlways (h : Test P x) (j : ι) (d : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (delayed j d i n)) ↔
        ¬P ∨ 1/2 ≤ r := by
  let : Nonempty ι := ⟨j⟩
  rw [binaryFit h.live.1 (delayPath j d) hr,jointSignal h _ (delayPath j d)]
  have hh : (P → ∀ n, ∑ i, delayed j d i n = 0) ↔ ¬P :=
    ⟨fun he hp => half_ne ((firstDelay j d).symm.trans (he hp d)),
      fun hn hp => (hn hp).elim⟩
  rw [hh]

end Dyad
