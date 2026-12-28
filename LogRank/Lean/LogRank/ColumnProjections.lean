module

public import LogRank.ColumnBound

/-! A family of projections separating any t distinct column names.
Encode a proposed failure at every position by storing a colliding
pair and overwriting one of its two equal values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

abbrev ArrayOf (Y : Type) (l q : ℕ) := Fin l → Y → Fin q

def Separates (z : ArrayOf Y l q) (t : ℕ) :=
  ∀ w : Fin t → Y, ∃ i, ∀ a b, z i (w a) = z i (w b) → w a = w b

theorem overwrite [DecidableEq Y] {p p' : Y → Fin q} {u v : Fin q} {x y : Y}
    (hne : x ≠ y) (he : p x = p y) (he' : p' x = p' y)
    (h : Function.update p x u = Function.update p' x v) : p = p' ∧ u = v := by
  have heq (w) (hw : w ≠ x) : p w = p' w := by simpa [hw] using congrFun h w
  refine ⟨funext fun w => ?_,by simpa using congrFun h x⟩
  by_cases hw : w = x
  · rw [hw,he,he',heq _ hne.symm]
  exact heq _ hw

theorem project_count [Fintype Y] [NeZero q]
    (bad : ∀ z : ArrayOf Y l q, ¬ Separates z t) :
    q^l ≤ Fintype.card Y ^ t * (t*t)^l := by
  classical
  have hu (z : ArrayOf Y l q) : ∃ w : Fin t → Y,
      ∀ i, ∃ a b, z i (w a) = z i (w b) ∧ w a ≠ w b := by
    have hh := bad z
    unfold Separates at hh
    push Not at hh
    exact hh
  choose w a b he hn using hu
  let encode (v : ArrayOf Y l q × (Fin l → Fin q)) :
      ArrayOf Y l q × ((Fin t → Y) × (Fin l → Fin t × Fin t)) :=
    (fun i => Function.update (v.1 i) (w v.1 (a v.1 i)) (v.2 i),
      w v.1,fun i => (a v.1 i,b v.1 i))
  have hi : Function.Injective encode := by
    rintro ⟨z,u⟩ ⟨z',u'⟩ hh
    obtain ⟨hp,hw,hj⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    have hh (i : Fin l) : z i = z' i ∧ u i = u' i := by
      have ha : a z i = a z' i := (Prod.mk.inj (congrFun hj i)).1
      have hb : b z i = b z' i := (Prod.mk.inj (congrFun hj i)).2
      have ht := he z' i
      have hv : Function.update (z i) (w z (a z i)) (u i) =
          Function.update (z' i) (w z' (a z' i)) (u' i) := congrFun hp i
      change w z = w z' at hw
      rw [← hw,← ha,← hb] at ht
      rw [← hw,← ha] at hv
      exact overwrite (hn z i) (he z i) ht hv
    exact Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)
  have hx := Fintype.card_le_of_injective encode hi
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := ArrayOf Y l q))
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hx

end LogRank.Literals
