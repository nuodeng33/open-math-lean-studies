import CurveMatching

/-! Joint control of all input words with one subgroup of functions. -/
namespace CurveTensor
open List
variable {I V B X : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

def price (c : Edge I V → ℤ) (es : List (Edge I V)) : ℤ :=
  (es.map c).prod

theorem factor {F : Forms I V B} {S : I → Prop} (h : Residual S F)
    (c : Edge I V → ℤ) (es : List (Edge I V)) :
    steps (delta (fun e => e.signed (c e))) es F =
      price c es • steps Edge.paired es F := by
  induction es generalizing S F with
  | nil =>
    change F = price c [] • F
    simp [price]
  | cons e es ih =>
    simp only [steps, AddMonoidHom.comp_apply]
    change steps _ es (e.signed (c e) F - F) =
      (c e * price c es) • steps Edge.paired es (e.paired F)
    rw [e.cancellation h.1, map_zsmul, ih (h.next e), mul_smul]

def observe (v : X → I → V) : (X → Forms I V B) →+ (X → B) :=
  AddMonoidHom.mk' (fun g x => g x (v x)) (by intro f g; rfl)

def action (c : X → Edge I V → ℤ) (e : Edge I V) :
    (X → Forms I V B) →+ (X → Forms I V B) :=
  AddMonoidHom.mk' (fun g x => e.signed (c x e) (g x))
    (by intro f g; funext x; exact map_add _ _ _)

theorem steps_action (c : X → Edge I V → ℤ) (es : List (Edge I V))
    (g : X → Forms I V B) (x : X) :
    steps (action c) es g x = steps (fun e => e.signed (c x e)) es (g x) := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => exact ih (action c e g)

theorem delta_action (c : X → Edge I V → ℤ) (es : List (Edge I V))
    (g : X → Forms I V B) (x : X) :
    steps (delta (action c)) es g x =
       steps (delta (fun e => e.signed (c x e))) es (g x) := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => exact ih (delta (action c) e g)

def generated (c : X → Edge I V → ℤ) (v : X → I → V)
    (all : List (Edge I V)) (j : ℕ) : AddSubgroup (X → B) :=
  AddSubgroup.closure {f | ∃ (es : List (Edge I V)) (G : Forms I V B),
    es <+ all ∧ j < es.length ∧ Matches (fun _ => False) es ∧
    Residual (indices (fun _ => False) es) G ∧
    f = fun x => price (c x) es • G (v x)}

theorem high_terms (c : X → Edge I V → ℤ) (v : X → I → V)
    (all : List (Edge I V)) (j : ℕ)
    (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B)
    (es : List (Edge I V)) (hs : es <+ all) (hj : j < es.length) :
    observe v (steps (delta (action c)) es (fun _ => (F : Forms I V B))) ∈
       generated c v all j := by
  have h := Residual.multi F
  have heq : observe v (steps (delta (action c)) es (fun _ => (F : Forms I V B))) =
      fun x => price (c x) es • (steps Edge.paired es (F : Forms I V B)) (v x) := by
    funext x
    change (steps (delta (action c)) es (fun _ => (F : Forms I V B)) x) (v x) = _
    rw [delta_action, factor h, Pi.smul_apply]
  rw [heq]
  by_cases hm : Matches (fun _ => False) es
  · apply AddSubgroup.subset_closure
    exact ⟨es,_,hs,hj,hm,h.all es,rfl⟩
  · rw [h.overlap _ hm]
    simp
    exact AddSubgroup.zero_mem _

end CurveTensor
