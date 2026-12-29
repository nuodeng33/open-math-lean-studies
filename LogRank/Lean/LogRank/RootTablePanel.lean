module

public import LogRank.RootTableWindow

/-! One fixed system of true signed responses defeats all rowwise corrections, regardless of their common ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

/-- A common list and selected domain defeat every attempted decrease with
the stated moment bounds. The new representation has extra mask budget. -/
def Resistant (f : X → Y → Bool) (b q k u : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : Matrix Y I ℝ) (T : Finset Y)
    (j : ℕ), j+b ≤ u ∧ T.Nonempty ∧ 2 * Fintype.card Y ≤ 2^u*T.card ∧
    (k:ℝ) < value z T ∧ Realizes f j z T ∧ Good z q T ∧
    ∀ {L U V J : Type} [Fintype L] [Nonempty L] [Fintype U] [Fintype V] [Fintype J]
      (P : L → Matrix I U ℝ) (Q : L → Matrix I V ℝ) (D : Matrix I J ℝ)
      (n : ℕ) (ε s c : ℝ), 6*(1+(n:ℝ)) ≤ ε*q →
      linked D P → Realizes f (j+b) (move z T D) T →
      0 < s → (s*(∑ i, RootPrice.roots (StatePick.view z T) i) ≤ value z T ∨
        s*mean (fun x => RootPrice.first (RootPrice.roots (StatePick.view z T)) (P x)) ≤ value z T) →
      0 ≤ c → 3*ε*(1+c) ≤ (1/2:ℝ)^6 →
      (∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1) →
      mean (fun x => ∑ v, ∑ u, (RootPrice.diagProbe
        (RootPrice.roots (StatePick.view z T)) (Q x) u v)^2) ≤ c * value z T →
      (∀ x, RootPrice.Weaker (P x) (Q x)) →
      ∃ x, ∀ S ⊆ T, S.Nonempty → T.card ≤ 2^n*S.card →
        ∀ v, ε * value z T < Moment.avg S (pays z T (P x) s v)

variable [Nonempty X] [Nonempty Y]

omit [Fintype I] in
theorem panel (hr : (commMatrix f).rank ≤ r) (hq : 0 < q)
    (hk : 0 < k) (hk' : k^2+1 ≤ u) (hu : fee q r ≤ u) (hb : rounds r*b ≤ u)
    (hn : ¬ ColumnCost.Affordable f u) : Resistant f b q k u := by
  have ht : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨j,hj,hdiff⟩ := window hr b ht
  obtain ⟨I,_,z,T,h⟩ := attain f (j*b) ht
  have hT := h.thick hr hu
  have hm : j*b+b ≤ u := by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right b hj).trans hb
  refine ⟨I,inferInstance,z,T,j*b,hm,h.inhabited,hT,?_,h.valid,h.stable,?_⟩
  · by_contra! he
    have ha : Realizes f u z T := h.valid.widen (by omega)
    exact hn (ha.finish h.inhabited he hk hk' hT).affordable
  intro L U V J _ _ _ _ _ P Q D n ε s c he hl hw hs hq' hc he' hm' hp' ho
  exact h.barrier ht hdiff he hl hw hs hq' hc he' hm' hp' ho

end LogRank.RootTable
