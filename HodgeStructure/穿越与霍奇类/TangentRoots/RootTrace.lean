import RootLattice
import Mathlib.Tactic.Linarith

namespace TangentRoots

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

variable {b : Form V ℤ} {s : Form V A}

/-- Only positive orthogonal tests are needed for the geometric input. -/
def NegativeInput (b : Form V ℤ) (s : Form V A) : Prop :=
  ∀ x, Active b x → ∃ u,
    let d := x + (2 : ℤ) • u
    b d d = -2 ∧
    (∃ z, b d z = 0 ∧ 0 < b z z) ∧
    (∀ y, b d y = 0 → 0 < b y y → (3 : ℤ) • s d y = 0)

def PositiveInput (b : Form V ℤ) (s : Form V A) : Prop :=
  ∃ w, b w w = 2 ∧ (5 : ℤ) • s w w = 0

theorem perturb {d : V} (ha : ClearOdd A)
    (hz : ∃ z, b d z = 0 ∧ 0 < b z z)
    (ht : ∀ y, b d y = 0 → 0 < b y y → (3 : ℤ) • s d y = 0) :
    ZeroOnPlane b s d := by
  obtain ⟨z,hz,hp⟩ := hz
  have hu : ∀ y, b d y = 0 → 0 < b y y → s d y = 0 :=
    fun y h₁ h₂ => ha 3 (s d y) (by decide) (ht y h₁ h₂)
  have hz₀ := hu z hz hp
  intro y hy
  let n := 1 - b y y
  have hb : 0 < b y y + n*(n*b z z) := by
    have hz₁ : 1 ≤ b z z := by omega
    nlinarith [mul_le_mul_of_nonneg_left hz₁ (sq_nonneg n), sq_nonneg (b y y),
      show n = 1 - b y y from rfl]
  have hpairs : 0 < b (y+n•z) (y+n•z) + b (y-n•z) (y-n•z) := by
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,zsmul_eq_mul,Int.cast_id]
    linarith
  rcases lt_or_ge 0 (b (y+n•z) (y+n•z)) with h|h
  · have h0 := hu (y+n•z) (by rw [map_add,map_smul,hy,hz,smul_zero,add_zero]) h
    simpa only [map_add,map_smul,hz₀,smul_zero,add_zero] using h0
  · have h0 := hu (y-n•z) (by rw [map_sub,map_smul,hy,hz,smul_zero,sub_zero]) (by omega)
    simpa only [map_sub,map_smul,hz₀,smul_zero,sub_zero] using h0

theorem NegativeInput.roots (ha : ClearOdd A) (hn : NegativeInput b s) : Roots b s := by
  intro x hx
  obtain ⟨u,_,hz,ht⟩ := hn x hx
  exact ⟨u,perturb ha hz ht⟩

/-- Integer linear combinations of products. -/
def evaluate (f : Form V A) : List (ℤ × V × V) → A
  | [] => 0
  | (k,x,y) :: L => k • f x y + evaluate f L

theorem evaluate_ratio {a : ℤ} {z : A} (h : ∀ x y, a • s x y = b x y • z)
    (L : List (ℤ × V × V)) : a • evaluate s L = evaluate b L • z := by
  induction L with
  | nil => rw [evaluate,evaluate,smul_zero,zero_smul]
  | cons t L ih =>
    obtain ⟨k,x,y⟩ := t
    rw [evaluate,evaluate,smul_add,add_smul,ih,smul_comm a k,h,smul_smul,zsmul_eq_mul,Int.cast_id]

theorem kill_even [Module.Finite ℤ V] (ha : ClearOdd A)
    (hb : Symmetric b) (hs : Symmetric s) (hn : NegativeInput b s)
    (hp : PositiveInput b s) (hne : ∃ x, Active b x) :
    ∀ L, 2 ∣ evaluate b L → evaluate s L = 0 := by
  obtain ⟨e,f,hodd,hprop⟩ := factor ha hb hs (hn.roots ha) hne
  obtain ⟨w,hw,hw'⟩ := hp
  have hc : (2 : ℤ) • s e f = 0 := by
    rw [← hw, ← hprop, ha 5 _ (by decide) hw',smul_zero]
  intro L ht
  obtain ⟨k,hk⟩ := ht
  apply ha (b e f) _ hodd
  rw [evaluate_ratio hprop,hk,mul_comm,mul_smul,hc,smul_zero]

end TangentRoots
