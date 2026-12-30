import FourWidth.Ranks
import FourWidth.Upper
import Mathlib.Algebra.Ring.Subring.Defs

namespace FourWidth

variable {D K : Type*} [CommRing D] [CommRing K] (ρ : D →+* K)

def glued : Subring (Fin 3 → D) where
  carrier := {x | ∀ i j, ρ (x i) = ρ (x j)}
  add_mem' := by
    intro x y hx hy i j
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,hx i j,hy i j]
  mul_mem' := by
    intro x y hx hy i j
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,hx i j,hy i j]
  one_mem' := by intro i j; rfl
  zero_mem' := by intro i j; rfl
  neg_mem' := by
    intro x hx i j
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,map_neg,hx i j]

def look (j : Fin 3) : glued ρ →+* D where
  toFun x := x.val j
  map_add' := by intros; rfl
  map_mul' := by intros; rfl
  map_zero' := rfl
  map_one' := rfl

variable {ρ} {p : D}

def pin (hp : ρ p = 0) (j : Fin 3) : glued ρ :=
  ⟨fun i => if i = j then p else 0, by
    intro i k
    by_cases h : i = j <;> by_cases g : k = j <;> simp [h,g,hp]⟩

theorem look_all (x y : glued ρ) (h : ∀ i, look ρ i x = look ρ i y) : x = y := by
  apply Subtype.ext
  exact funext h

theorem look_pin (hp : ρ p = 0) (j : Fin 3) : look ρ j (pin hp j) = p := by
  change (if j = j then p else 0) = p
  simp

theorem pin_at (hp : ρ p = 0) (j : Fin 3) : At (look ρ) j (pin hp j) := by
  intro i h
  change (if i = j then p else 0) = 0
  simp [h]

theorem disjoint (hp : ρ p = 0) {i j : Fin 3} (h : i ≠ j) :
    pin hp i * pin hp j = 0 := by
  apply look_all
  intro k
  rw [map_mul,map_zero]
  by_cases hk : k = i
  · rw [hk,pin_at hp j i h,mul_zero]
  rw [pin_at hp i k hk,zero_mul]

theorem onto (hs : Function.Surjective ρ) (j : Fin 3) :
    Function.Surjective (ρ.comp (look ρ j)) := by
  intro a
  obtain ⟨v,hv⟩ := hs a
  exact ⟨⟨fun _ => v, fun _ _ => rfl⟩,hv⟩

def triple (hp : ρ p = 0) (n : ℕ) :=
  sample (pin hp 0) (pin hp 1) (pin hp 2) (n+2)

theorem arbitrary_rank [IsDomain D] (hp : ρ p = 0) (hn : p ≠ 0)
    (hs : Function.Surjective ρ) (n : ℕ) :
    ∃ f : (Fin n → K) → (Fin (n+2+1) → glued ρ),
      (∀ v, Eval (triple hp n) (f v) = 0 ∧ f v ∈ Generated (triple hp n) 4) ∧
      ∀ v v', f v - f v' ∈ Generated (triple hp n) 3 ↔ v = v' := by
  apply three_separate (π := look ρ 0) (π' := look ρ 1) (π'' := look ρ 2)
    (res := ρ) (res' := ρ) (res'' := ρ)
    (disjoint hp (by decide)) (disjoint hp (by decide)) (disjoint hp (by decide))
  · rwa [look_pin]
  · rwa [look_pin]
  · rwa [look_pin]
  · exact fun x => x.property 0 1
  · exact fun x => x.property 0 2
  exact onto hs _

end FourWidth
