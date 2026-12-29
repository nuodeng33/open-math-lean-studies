import CutDelay

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

variable {L : Type} [AddCommGroup L]
variable {O : AddSubgroup L} {a : ι → L} {w : L} {u : L →+ ℤ}
variable {π : L →+ H}

theorem allSignalsFromPeriod (h : PeriodInput P t x O a w π u)
    (b : ι → ℕ → Phase) (hb : ∀ i, Chain (b i)) :
    (∀ j, ∃ f : G →+ Phase, ∀ i, i ≠ j → ∀ n, f (x i n) = b i n) ∧
    ((∃ f : G →+ Phase, ∀ i n, f (x i n) = b i n) ↔
        (P → ∀ n < t, ∑ i, b i n = 0)) ∧
    (∀ f : G →+ Phase, Set.Finite (Set.range f) → ∀ i n, f (x i n) = 0) ∧
    (∀ r : ℚ, 0 ≤ r → ((∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (b i n)) ↔
        (P → ∀ n < t, ∑ i, b i n = 0) ∨ 1/2 ≤ r)) := by
  have hc := capFromPeriod h
  exact ⟨omitCap hc hb,cap_iff hc hb,fun f hf i => finite_values (hc.chains i) f hf,
    fun r hr => by rw [binaryFit hc.chains hb hr,cap_iff hc hb]; rfl⟩

variable [DecidableEq ι]

theorem supportChange {J : Type} [AddCommGroup J] {e : ι → ℕ → J}
    (h : PeriodInput P t x O a w π u) (he : Test P e) (j : ι) (d : ℕ)
    {r : ℚ} (hr : 0 ≤ r) (hr' : r < 1/2) :
    ((∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (delayed j d i n)) ∧
      ¬∃ f : J →+ Phase, ∀ i n, Within r (f (e i n)) (delayed j d i n)) ↔
        P ∧ t ≤ d := by
  rw [delayCost (capFromPeriod h) j d hr,delayAlways he j d hr]
  have hn := hr'.not_ge
  tauto

theorem degreeTwo [Nonempty ι] (h : PeriodInput P 1 x O a w π u) :
    (∀ z, row x 1 z = 0 → ∀ i, (2:ℤ) ∣ z i) ∧
    (P ↔ ∑ i, x i 0 = 0) ∧
    (∀ j : ι, ∃ f : G →+ Phase, ∀ i n, f (x i n) = delayed j 1 i n) ∧
    (∀ j : ι, P ↔ ∀ r : ℚ, 0 ≤ r → r < 1/2 →
       ¬∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (delayed j 0 i n)) := by
  have hc := capFromPeriod h
  refine ⟨hc.obstruction,⟨fun hp => hc.start hp 0 (by decide),?_⟩,
    fun j => (delayTest hc j 1).mpr (.inr le_rfl),fun j => ⟨?_,?_⟩⟩
  · intro hs
    exact ((hc.zeroSet _ hs).resolve_left Finset.univ_nonempty.ne_empty).2
  · intro hp r hr ht hf
    rcases (delayCost hc j 0 hr).mp hf with (hn|hh)|hh
    · exact hn hp
    · omega
    · exact ht.not_ge hh
  · intro hy
    by_contra hn
    exact hy 0 le_rfl (half_pos zero_lt_one)
      ((delayCost hc j 0 le_rfl).mpr (.inl (.inl hn)))

end Dyad
