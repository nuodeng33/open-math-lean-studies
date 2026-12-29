module

public import RankCompetition.TR05.JetTerminalPairs
public import RankCompetition.TR05.JetCircuitSeparation

/-!
A monomial seed reads a radial list on a rectangular set of coordinates.
An independent family detected outside an existing support adds its full size.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit Polynomial

namespace Plain
variable {a b k L N : ℕ}

/-- Coordinate (i,j) carries the monomial of degree i + k*j. -/
def seed (a b k : ℕ) : Seed (Fin a) (Fin b) :=
  ((fun i => X^i.val,fun j => X^(k*j.val)),(0,0))

def slot (hk : 0 < k) (hroom : N ≤ k*L) (p : Fin N) : Fin k × Fin L :=
  (⟨p.val%k,Nat.mod_lt _ hk⟩,⟨p.val/k,(Nat.div_lt_iff_lt_mul hk).mpr
    ((p.isLt.trans_le hroom).trans_eq (Nat.mul_comm _ _))⟩)

theorem read (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hka : k ≤ a) (hl : L ≤ b)
    (hroom : N ≤ k*L) (p q : Fin N) :
    line (seed a b k) q.val
        (early ha 0 (slot hk hroom p).1.val,early hb 0 (slot hk hroom p).2.val) =
      if p = q then 1 else 0 := by
  have h₁ : p.val%k < a := (Nat.mod_lt _ hk).trans_le hka
  have h₂ : p.val/k < b := (slot hk hroom p).2.isLt.trans_le hl
  simp only [line,term,seed,early,slot,zero_add,Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂,← pow_add,Nat.mod_add_div,coeff_X_pow]
  simp [Fin.ext_iff,eq_comm]

end Plain

theorem plain {a b k L N : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hka : k ≤ a) (hl : L ≤ b) (hroom : N ≤ k*L) :
    ∃ z : Seed (Fin a) (Fin b), LinearIndependent ℝ (fun p : Fin N =>
      fun v : Fin k × Fin L => line z p.val (early ha 0 v.1.val,early hb 0 v.2.val)) := by
  refine ⟨Plain.seed a b k,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro f h p
  have he := congrFun h (Plain.slot hk hroom p)
  rw [Finset.sum_apply] at he
  simpa [Pi.smul_apply,Plain.read ha hb hk hka hl hroom] using he

theorem gain {A B T J : Type} [Fintype A] [Fintype B] [Fintype J]
    (W : Space A B) {R : Region A B} {m : ℕ} (h : Stock W m R)
    (v : J → Grid A B) (p : T → A × B) (hv : ∀ j, v j ∈ W)
    (hp : ∀ t, ¬ R (p t).1 (p t).2)
    (hi : LinearIndependent ℝ (fun j => fun t => v j (p t))) :
    m + Fintype.card J ≤ finrank ℝ W := by
  obtain ⟨U,hu,he,hb⟩ := h
  let f := U.subtype.coprod (Fintype.linearCombination ℝ v)
  let g := Fintype.linearCombination ℝ (fun j => fun t => v j (p t))
  have hr : f.range ≤ W := by
    rintro _ ⟨⟨u,c⟩,rfl⟩
    change u.val + Fintype.linearCombination ℝ v c ∈ W
    rw [Fintype.linearCombination_apply]
    exact W.add_mem (hu u.property) (W.sum_mem fun j _ => W.smul_mem _ (hv j))
  have read (u : U) (c : J → ℝ) (t : T) : f (u,c) (p t) = g c t := by
    change (u.val + Fintype.linearCombination ℝ v c) (p t) = g c t
    have hz : u.val (p t) = 0 := hb _ u.property _ _ (hp t)
    simp only [g,Pi.add_apply,hz,zero_add,Fintype.linearCombination_apply,Grid,
      Finset.sum_apply,Pi.smul_apply]
  have inj : Function.Injective f := by
    rintro ⟨u,c⟩ ⟨w,d⟩ e
    have hcd : c = d := by
      apply linearIndependent_iff_injective_fintypeLinearCombination.mp hi
      exact funext fun t => (read u c t).symm.trans ((congrFun e (p t)).trans (read w d t))
    subst d
    change u.val + Fintype.linearCombination ℝ v c = w.val + Fintype.linearCombination ℝ v c at e
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have hd := Submodule.finrank_mono hr
  rwa [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_pi,he] at hd

end RankCompetition.TR05.Jet.Terminal
