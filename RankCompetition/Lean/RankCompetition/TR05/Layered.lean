import RankCompetition.TR05.Grouped
import RankCompetition.TR05.MultiSchedule
import RankCompetition.TR05.MultiFinish

/-!
A collision test with q labels in each coefficient row. The full
residual product is retained in the argument. This improves the
single-label test when the complementary modes have enough room.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block

namespace RankCompetition.TR05

variable {d r q : ℕ} {n : Fin d → ℕ}

namespace Pair.Block

variable {p : Entry n} (S : Finset (Fin d))

theorem multi_test {a b : Fin r} (hab : a ≠ b) (w : Space p r) (hb : amps w b = 0)
    (hs : ∀ i ∈ ordinary a b, amps w i = 1)
    {J : Type} [DecidableEq J] {P : Growth.Plan (Fin r) J} [Nonempty (Coord p Sᶜ)]
    (hy : Growth.Select (chart p S) (labels a b hab) P (read S w))
    (hx : ∀ j, Growth.RowTest (chart p Sᶜ) (labels a b hab) P j (read Sᶜ w))
    (h₀ : read Sᶜ w b = 0) (h₁ : read Sᶜ w a = 1) : Test a b w := by
  intro v ht hv
  have hg := (chart p S).silent (chart p Sᶜ) (labels a b hab)
    (read S w) (read S v) (read Sᶜ w) (read Sᶜ v) (amps w) (amps v) hb hs (by
      intro l q
      have h := hv (join S l q)
      simp_rw [formula S hab] at h
      exact h)
  obtain ⟨⟨ha,hb',ha',hb'',htb⟩,ho⟩ := Growth.finish hg hy hx h₀ h₁
  have he (i : Fin r) : read S v i = 0 ∧ read Sᶜ v i = 0 ∧ amps v i = 0 := by
    by_cases hi : i = a
    · subst i; exact ⟨ha,ha',ht⟩
    by_cases hj : i = b
    · subst i; exact ⟨hb',hb'',htb⟩
    exact ho _ (by simp [labels,ordinary,hi,hj])
  rw [← pack_read S v, show read S v = 0 from funext fun i => (he i).1,
    show read Sᶜ v = 0 from funext fun i => (he i).2.1,
    show amps v = 0 from funext fun i => (he i).2.2]
  ext ⟨i,o⟩
  cases o with
  | none => rfl
  | some a =>
    obtain ⟨j,k⟩ := a
    simp only [pack,WithLp.ofLp_toLp]
    split <;> rfl

theorem exists_multi (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hs : S.Nonempty) (ht : 2 ≤ (Sᶜ).card)
    (hc : 2 ≤ ∏ i ∈ S, n i) (hq : r ≤ (∏ i ∈ S, n i) * q)
    (hu : (q + ∑ i ∈ Sᶜ, (n i - 1)) * ((∑ i ∈ Sᶜ, (n i - 1)) + 1) < ∏ i ∈ Sᶜ, n i)
    (hv : r + q * (∑ i ∈ Sᶜ, (n i - 1)) ≤ ∏ i ∈ Sᶜ, n i) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  let H := labels a b hab
  have h : 2 + H.s.card = r := ord_card hab
  let : Nonempty (Coord p S) := has_coord p S hn hs
  let : Nonempty (Coord p Sᶜ) := has_coord p Sᶜ hn (card_pos.mp (by omega))
  obtain ⟨P,hP⟩ := Growth.schedule H rfl rfl hc hq
  obtain ⟨y,hy⟩ := Growth.select (chart p S) H P (by rw [card_cell,Fintype.card_fin])
  obtain ⟨x,h₀,h₁,hx⟩ := Growth.residual p (S:=Sᶜ) H P hn ht hP
    (by rw [card_coord,card_cell]; exact hu)
    (by rw [h,card_coord,card_cell]; exact hv)
  let m (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  refine ⟨p,a,b,pack S p y x m,hab,?_,?_⟩
  · change m a = 0
    simp [m,ordinary]
  · apply multi_test S hab (P:=P)
    · simp [m,ordinary]
    · intro i hi; simp [m,hi]
    · rw [read_pack];exact hy
    · rw [read_compl_pack];exact hx
    · rw [read_compl_pack];exact h₀
    · rw [read_compl_pack];exact h₁

end Pair.Block

/-- A group of c coordinate rows admits up to q summands per row. -/
theorem multi_grouped (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (S : Finset (Fin d)) (hs : S.Nonempty) (ht : 2 ≤ (Sᶜ).card)
    (hc : 2 ≤ ∏ i ∈ S, n i) (hq : r ≤ (∏ i ∈ S, n i) * q)
    (hu : (q + ∑ i ∈ Sᶜ, (n i - 1)) * ((∑ i ∈ Sᶜ, (n i - 1)) + 1) < ∏ i ∈ Sᶜ, n i)
    (hv : r + q * (∑ i ∈ Sᶜ, (n i - 1)) ≤ ∏ i ∈ Sᶜ, n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨_,_,_,_,hab,hx,hw⟩ := Pair.Block.exists_multi S hn hr hs ht hc hq hu hv
  exact ⟨Pair.infinite_of_test hd hn hr hg hab hx hw,Pair.angular hd hn hr hg⟩

end RankCompetition.TR05
