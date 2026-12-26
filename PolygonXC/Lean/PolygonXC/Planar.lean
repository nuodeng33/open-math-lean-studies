module

public import PolygonXC.Strategies
public import PolygonXC.GlobalColumns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Square-root width with a bounded number of dictionaries for planar evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

variable {n m j k r : ℕ} {A : Fin n → Fin m → ℝ} {C : ℝ}

theorem Width.pad {I J : Type} {M : I → J → ℝ} {s t : ℕ} (h : Width M s) (hst : s ≤ t) :
    Width M t := by
  induction hst with
  | refl => exact h
  | step _ ih =>
    obtain ⟨U,hU,h⟩ := ih
    refine ⟨fun i => Fin.cons 0 (U i),?_,?_⟩
    · intro i a
      cases a using Fin.cases
      · exact le_rfl
      · exact hU i _
    intro j
    obtain ⟨c,hc,he⟩ := h j
    refine ⟨Fin.cons 0 c,?_,?_⟩
    · intro a
      cases a using Fin.cases
      · exact le_rfl
      · exact hc _
    intro i
    simp [Fin.sum_univ_succ, he]

/-- Columns are nonnegative multiples of affine values at planar parameters. -/
def Planar (A : Fin n → Fin m → ℝ) : Prop :=
  ∃ x y s : Fin m → ℝ, (∀ l, 0 ≤ s l) ∧
    ∀ i, ∃ a b c : ℝ, (∀ l, 0 ≤ a * x l + b * y l + c) ∧
      ∀ l, A i l = s l * (a * x l + b * y l + c)

theorem Planar.restrict (h : Planar A) (f : Fin k → Fin m) :
    Planar (fun i l => A i (f l)) := by
  obtain ⟨x,y,s,hs,h⟩ := h
  refine ⟨x ∘ f,y ∘ f,s ∘ f,fun l => hs _,?_⟩
  intro i
  obtain ⟨a,b,c,hp,he⟩ := h i
  exact ⟨a,b,c,fun l => hp _,fun l => he _⟩

theorem Planar.width (h : Planar A) (hm : 0 < m) (hp : 0 < C) (hc : ChainBound C)
    (hr : 2 * C * Real.sqrt m + 5 ≤ r) : Width A r := by
  obtain ⟨x,y,s,hs,h⟩ := h
  obtain ⟨t,U,ht,hU,hf⟩ := affineWidth_of_chainBound hp hc hm x y
  have h₀ (i : Fin n) : ∃ u : Fin t → ℝ, (∀ z, 0 ≤ u z) ∧
      ∀ l, A i l = s l * ∑ z, U l z * u z := by
    obtain ⟨a,b,c,hp',he⟩ := h i
    obtain ⟨u,hu,he'⟩ := hf a b c hp'
    exact ⟨u,hu,fun l => (he l).trans (congrArg (s l * ·) (he' l))⟩
  choose V hV he using h₀
  apply Width.pad (s := t) _ (by exact_mod_cast ht.trans hr)
  refine ⟨V,hV,fun l => ⟨fun z => s l * U l z,fun z => mul_nonneg (hs _) (hU _ _),?_⟩⟩
  intro i
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

namespace Dictionary

theorem upper [NeZero n] [NeZero m] (h : Planar A) (hA : ∀ i l, A i l ≤ 2)
    (hp : 0 < C) (hc : ChainBound C)
    (hj : 1 ≤ j) (hk : m ≤ j*k) (hr : 2 * C * Real.sqrt k + 5 ≤ r) :
    menuValue A r j = 0 := by
  classical
  have hkp : 0 < k := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.mul_zero] at hk
    exact NeZero.ne m (Nat.eq_zero_of_le_zero hk)
  let e : Fin m ↪ Fin j × Fin k :=
    (Fin.castLEEmb hk).trans finProdFinEquiv.symm.toEmbedding
  let g := Function.invFun e
  have hd (t : Fin j) :=
    normalized (fun i l => hA i (g (t,l))) ((h.restrict (fun l : Fin k => g (t,l))).width hkp hp hc hr)
  choose D a he using hd
  rw [menuValue_zero_iff A _ hj, outputs_mem]
  refine ⟨D,fun l => (e l).1,fun l => a (e l).1 (e l).2,?_⟩
  intro l
  rw [he]
  have eq : g ((e l).1,(e l).2) = l := Function.leftInverse_invFun e.injective l
  funext i
  change A i (g ((e l).1,(e l).2)) = A i l
  rw [eq]

end Dictionary
end PolygonXC
