import RankCompetition.TR05.GroupFormula

/-!
A rank witness made entirely inside the original Segre product. No
identifiability assumption on a larger tensor format is used.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} (S : Finset (Fin d))


theorem test {a b : Fin r} (hab : a ≠ b) (w : Space p r) (hb : amps w b = 0)
    (hs : ∀ i ∈ ordinary a b, amps w i = 1)
    (hy : (chart p S).Rows (labels a b hab) (read S w))
    (hx : (chart p Sᶜ).Good (labels a b hab) (read Sᶜ w)) : Test a b w := by
  intro v ht hv
  have hg := (chart p S).silent (chart p Sᶜ) (labels a b hab)
    (read S w) (read S v) (read Sᶜ w) (read Sᶜ v) (amps w) (amps v) hb hs (by
      intro l q
      have h := hv (join S l q)
      simp_rw [formula S hab] at h
      exact h)
  obtain ⟨⟨ha,hb',ha',hb'',htb⟩,ho⟩ := hg.collapse hy hx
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

theorem exists_test (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hs : S.Nonempty) (ht : 2 ≤ (Sᶜ).card)
    (hu : r ≤ ∏ i ∈ S, n i)
    (hv : r + (∑ i ∈ Sᶜ, (n i - 1)) ≤ ∏ i ∈ Sᶜ, n i) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  let H := labels a b hab
  have h : 2 + H.s.card = r := ord_card hab
  let : Nonempty (Coord p S) := has_coord p S hn hs
  obtain ⟨y,hy⟩ := (chart p S).rows H (by rw [card_cell,h]; exact hu)
  obtain ⟨q,hq⟩ := quadratic p Sᶜ hn ht
  obtain ⟨x,hx⟩ := (chart p Sᶜ).good H hq (by
    rw [card_coord,card_cell]
    omega)
  let m (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  refine ⟨p,a,b,pack S p y x m,hab,?_,?_⟩
  · change m a = 0
    simp [m,ordinary]
  · apply test S hab
    · simp [m,ordinary]
    · intro i hi; simp [m,hi]
    · rw [read_pack];exact hy
    · rw [read_compl_pack];exact hx

end RankCompetition.TR05.Pair.Block
