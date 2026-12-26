module

public import TensorFrontiers.TR10.Cubic.Upper.Cofactors

/-! Checking the four components of an edge identity in disjoint natural-number lanes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper.Lanes

def block (v : Fin 4 → ℕ) : ℕ :=
  v 0 + 4096 * (v 1 + 4096 * (v 2 + 4096 * v 3))

theorem block_add (v w : Fin 4 → ℕ) :
    block (fun i => v i + w i) = block v + block w := by
  unfold block
  ring

theorem block_mul (k : ℕ) (v : Fin 4 → ℕ) :
    block (fun i => k * v i) = k * block v := by
  unfold block
  ring

theorem block_inj {v w : Fin 4 → ℕ} (hv : ∀ i, v i < 4096)
    (hw : ∀ i, w i < 4096) (he : block v = block w) (i : Fin 4) : v i = w i := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have g0 := hw 0
  have g1 := hw 1
  have g2 := hw 2
  unfold block at he
  have step {a b c d : ℕ} (ha : a < 4096) (hb : b < 4096)
      (he' : a + 4096 * c = b + 4096 * d) : a = b ∧ c = d := by omega
  obtain ⟨e₀,k⟩ := step h0 g0 he
  obtain ⟨e₁,k⟩ := step h1 g1 k
  obtain ⟨e₂,e₃⟩ := step h2 g2 k
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃

structure Word where
  get : Fin 4 → ℕ
  small : ∀ i, get i ≤ 16

def Word.key (x : Word) : ℕ := block x.get

def Word.mass (x : Word) : ℕ := x.key % 4095

def Word.val (x : Word) (i : Fin 4) : ℂ := (x.get i : ℂ) - 8

def unitBlock := block (fun _ => 1)

theorem Word.mass_eq (x : Word) : x.mass = ∑ i, x.get i := by
  have h : x.get 0 + x.get 1 + x.get 2 + x.get 3 < 4095 :=
    by have := x.small 0; have := x.small 1; have := x.small 2; have := x.small 3; omega
  rw [Word.mass, Word.key, block, Fin.sum_univ_four]
  rw [show x.get 0 + 4096 * (x.get 1 + 4096 * (x.get 2 + 4096 * x.get 3)) =
      x.get 0 + x.get 1 + x.get 2 + x.get 3 +
        4095 * (x.get 1 + 4097 * x.get 2 + 16781313 * x.get 3) by ring]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem Word.mass_le (x : Word) : x.mass ≤ 64 := by
  rw [x.mass_eq, Fin.sum_univ_four]
  have := x.small 0
  have := x.small 1
  have := x.small 2
  have := x.small 3
  omega

theorem Word.sum_val (x : Word) : (∑ i, x.val i) = (x.mass : ℂ) - 32 := by
  rw [x.mass_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  unfold Word.val
  push_cast
  ring

def primaryOK (x y z : Word) : Bool := x.key + y.key == z.key + 8 * unitBlock

def normalized (x : Word) : Bool := x.mass == 32

def secondaryOK (x y a b d : Word) : Bool :=
  a.key + b.key + y.mass * x.key + 8 * x.mass * unitBlock + 32 * y.key ==
    d.key + 8 * unitBlock + x.mass * y.key + 8 * y.mass * unitBlock + 32 * x.key

theorem primary_sound {x y z : Word} (he : primaryOK x y z = true) (i : Fin 4) :
    z.val i - x.val i = y.val i := by
  have hk : block (fun r => x.get r + y.get r) = block (fun r => z.get r + 8 * 1) := by
    rw [block_add,block_add,block_mul]
    exact beq_iff_eq.mp he
  have hn := block_inj (fun r => by have := x.small r; have := y.small r; omega)
    (fun r => by have := z.small r; omega) hk i
  have hc := congrArg (fun a : ℕ => (a : ℂ)) hn
  simp only [Nat.cast_add, Nat.cast_mul,Nat.cast_ofNat, Nat.cast_one] at hc
  unfold Word.val
  linear_combination -hc

theorem normalized_sound {x : Word} (he : normalized x = true) :
    (∑ i, x.val i / 2) = 0 := by
  have h : x.mass = 32 := beq_iff_eq.mp he
  simp only [div_eq_mul_inv, ← Finset.sum_mul, x.sum_val, h]
  norm_num

private theorem small_lane (x y a b : Word) (i : Fin 4) :
    a.get i + b.get i + y.mass * x.get i + 8 * x.mass + 32 * y.get i < 4096 := by
  have h := Nat.mul_le_mul y.mass_le (x.small i)
  have := x.mass_le
  have := y.small i
  have := a.small i
  have := b.small i
  omega

theorem secondary_sound {x y a b d : Word} (he : secondaryOK x y a b d = true)
    (i : Fin 4) :
    b.val i/2 - d.val i/2 + a.val i/2 =
      ((∑ e, x.val e) * y.val i - x.val i * (∑ e, y.val e))/2 := by
  let left := fun r => a.get r + b.get r + y.mass * x.get r +
    8*x.mass*1 + 32*y.get r
  let right := fun r => d.get r + 8*1 + x.mass * y.get r +
    8*y.mass*1 + 32*x.get r
  have hk : block left = block right := by
    unfold left right
    simp only [block_add,block_mul]
    exact beq_iff_eq.mp he
  have hl (r : Fin 4) : left r < 4096 := by simpa [left] using small_lane x y a b r
  have hr (r : Fin 4) : right r < 4096 := by
    have h := small_lane y x d (⟨fun _ => 8, by intros; decide⟩) r
    simpa [right] using h
  have hc := congrArg (fun t : ℕ => (t : ℂ)) (block_inj hl hr hk i)
  dsimp only [left,right] at hc
  push_cast at hc
  rw [x.sum_val,y.sum_val]
  unfold Word.val
  linear_combination hc / 2

end TensorFrontiers.TR10.Cubic.Upper.Lanes
