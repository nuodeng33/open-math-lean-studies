module

public import RankCompetition.TR05.DoubleCheck
public import RankCompetition.TR05.DoubleLayout

/-!
Use a checked residual system in the normalized real pivot chart.
At each site the pole-free logarithmic conversion is a linear
isomorphism on the weights. Only its kernel implication is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

open RankCompetition.TR05.Confluence.Band.Search

variable (p : Full n) (e : Fin h ≃ Coord p S)

def raw (f : Fin h → ℕ) : Raw n S :=
  fun i j => if z : j = p i then 1 else (f (e.symm ⟨i,j,z⟩) : ℝ)

def motionRow (f g : Fin h → ℕ) : Mixed.Input n S :=
  (raw p e f,(liftData p (0,fun j => (g (e.symm j) : ℝ))).2)

theorem regular (f g : Fin h → ℕ) (hf : ∀ j, 0 < f j) :
    Nonvanishing (motionRow p e f g).1 := by
  intro i j
  by_cases hz : j = p i
  · simp [motionRow,raw,hz]
  simpa only [motionRow,raw,dite_eq_right hz] using
    (show (f (e.symm ⟨i,j,hz⟩) : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (hf _).ne')

theorem product (f : Fin h → ℕ) (q : Cell n S) :
    prodCell (raw p e f) q = ∏ i ∈ mask p S q, (f (e.symm i) : ℝ) := by
  have he := val_eq p S (fun i => (f (e.symm i) : ℝ)) q
  exact he.symm

theorem columns (f g : Fin h → ℕ) (q : Cell n S) (s : Finset (Fin h))
    (hs : mask p S q = s.map e.toEmbedding) (v : Mixed.Core p S) :
    Mixed.model p (motionRow p e f g) v q = (∏ j ∈ s, (f j : ℝ)) *
      (v.1.1 + ∑ j ∈ s, v.1.2 (e j) +
        (∑ j ∈ s, (g j : ℝ)) * ∑ j ∈ s, v.2 (e j)) := by
  have ht : Mixed.ell (motionRow p e f g).2 q =
      ∑ j ∈ mask p S q, (g (e.symm j) : ℝ) := (sum_mask p q _).symm
  rw [Mixed.formula,ht,show (motionRow p e f g).1 = raw p e f from rfl,
    product,hs]
  simp [sum_map,prod_map]

theorem test {x u : Positions h k} {l : List (List (Fin h))} (hcl : Clean x u l)
    (hp : ∀ i j, 0 < x i j)
    (hr : ∀ s ∈ l, ∃ q, mask p S q = s.toFinset.map e.toEmbedding) :
    Band.Fits (chart p S) k := by
  let z (i) := motionRow p e (x i) (u i)
  have hz (i) : Nonvanishing (z i).1 := regular p e _ _ (hp i)
  refine ⟨fun i => Mixed.place p (z i),?_⟩
  intro v hv
  let w (i) := Mixed.convertData p (z i) (v i)
  have he (s) (hs : s ∈ l) :
      expression (fun i => (w i).1.1) (fun i j => (w i).1.2 (e j))
        (fun i j => (w i).2 (e j)) x u s.toFinset = 0 := by
    obtain ⟨q,hq⟩ := hr s hs
    have ht : (∑ i, Mixed.model p (z i) (w i) q) = 0 := by
      simp only [w,Mixed.convert_apply p (hz _)]
      simpa only [Finset.sum_apply,Pi.zero_apply,Mixed.actual,doublet_apply,Band.main_formula]
        using congrFun hv q
    simpa only [z,columns p e _ _ q s.toFinset hq,expression] using ht
  obtain ⟨ha,hb,hc⟩ := hcl _ _ _ he
  funext i
  apply Mixed.convert_kernel p (hz i)
  change w i = 0
  refine Prod.ext (Prod.ext (congrFun ha i) ?_) ?_
  · funext l
    obtain ⟨j,rfl⟩ := e.surjective l
    exact congrFun (congrFun hb i) j
  funext l
  obtain ⟨j,rfl⟩ := e.surjective l
  exact congrFun (congrFun hc i) j

end RankCompetition.TR05.Radix.Doubles
