import DyadPhase

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

def request [DecidableEq ι] (j i : ι) (n : ℕ) : Phase :=
  if i = j then unitPath n else 0

theorem finiteZero (h : Test P x) (f : G →+ Phase) (hf : Set.Finite (Set.range f)) :
    ∀ i n, f (x i n) = 0 := fun i => finite_values (h.live.1 i) f hf

variable [DecidableEq ι]

omit [Fintype ι] in
theorem requestGood (i j : ι) : Chain (request j i) := by
  by_cases e : i = j
  · rw [show request j i = unitPath from funext fun n => by simp [request,e]]
    exact unitChain
  · unfold request
    simp only [ite_eq_right e]
    exact ⟨smul_zero _,fun _ => smul_zero _⟩

theorem properExact (h : Test P x) (j : ι) (s : Set ι) (hs : ∃ k, k ∉ s) :
    ∃ f : G →+ Phase, ∀ i ∈ s, ∀ n, f (x i n) = request j i n :=
  askProper h (fun i => requestGood i j) s hs

theorem permitted_iff (h : Test P x) (j : ι) :
    (∃ f : G →+ Phase, ∀ i n, f (x i n) = request j i n) ↔ ¬P := by
  let : Nonempty ι := ⟨j⟩
  rw [jointSignal h _ (fun i => requestGood i j)]
  constructor
  · intro he hp
    have hy := he hp 0
    have hv : (∑ i, request j i 0) = half := by simp [request,starts]
    exact half_ne (hv.symm.trans hy)
  · exact fun e hp => (e hp).elim

theorem firstFit {a b : Phase} {r : ℚ} (hr : r < 1/2)
    (ha : (2:ℕ) • a = 0) (hb : (2:ℕ) • b = 0)
    (ht : Within r a b) : a = b := by
  have e : (2:ℕ) • (a-b) = 0 := by rw [smul_sub,ha,hb,sub_self]
  rcases onlyHalf _ e with h|h
  · exact sub_eq_zero.mp h
  · have g : Within r 0 half := by
      obtain ⟨t,he,hl⟩ := ht
      refine ⟨-t,?_,by rwa [abs_neg]⟩
      rw [AddCircle.coe_neg,he,h,zero_sub]
    exact (not_lt_of_ge (tightHalf.mp g) hr).elim

theorem cost_iff (h : Test P x) (j : ι) {r : ℚ} (hr : 0 ≤ r) :
    (∃ f : G →+ Phase, ∀ i, Within r (f (x i 0)) (request j i 0)) ↔
      (¬P ∨ 1/2 ≤ r) := by
  constructor
  · rintro ⟨f,hf⟩
    by_cases hp : P
    · right
      by_contra! ht
      have he (i : ι) := firstFit ht (signal (h.live.1 i) f).first
        (requestGood i j).first (hf i)
      have hs : (∑ i, f (x i 0)) = 0 := by rw [←map_sum,h.live.2 hp,map_zero]
      simp_rw [he] at hs
      have hv : (∑ i, request j i 0) = half := by simp [request,starts]
      exact half_ne (hv.symm.trans hs)
    · exact .inl hp
  · rintro (hp|hq)
    · obtain ⟨f,hf⟩ := (permitted_iff h j).mpr hp
      exact ⟨f,fun i => by rw [hf]; exact fitSame hr _⟩
    · refine ⟨0,fun i => ?_⟩
      by_cases hi : i = j
      · simpa [request,hi,starts] using tightHalf.mpr hq
      · simpa [request,hi] using fitSame hr 0

end Dyad
