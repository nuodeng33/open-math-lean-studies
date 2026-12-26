module

public import TensorFrontiers.TR19.Hopf.Coeff

/-! Evaluation on products of hemispheres follows the same recurrence as the parity coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

variable {X Y Z : Type} [Zero X] [Zero Y] [Zero Z]
    [InvolutiveNeg X] [InvolutiveNeg Y] [InvolutiveNeg Z]
    (P : Family X) (Q : Family Y) (R : Family Z)

structure Laws (ms : List (Mark X Y Z)) : Prop where
  x : ∀ m ∈ ms, Law actX m
  y : ∀ m ∈ ms, Law actY m
  z : ∀ m ∈ ms, Law actZ m

theorem Laws.tail {m : Mark X Y Z} {ms : List (Mark X Y Z)} (h : Laws (m::ms)) :
    Laws ms :=
  ⟨fun t ht => h.x t (List.mem_cons_of_mem _ ht),fun t ht => h.y t (List.mem_cons_of_mem _ ht),
    fun t ht => h.z t (List.mem_cons_of_mem _ ht)⟩

theorem total_reflect {i j k : ℕ} (hi : i < P.top) (hj : j < Q.top) (hk : k < R.top)
    (A : Action X Y Z) {m : Mark X Y Z} {ms : List (Mark X Y Z)}
    (ha : ∀ t ∈ m::ms, Law A t) (hd : i+j+k=ms.length) :
    total P Q R i j k ((anchor m * value ms) + pull A.u A.v A.w (anchor m * value ms)) =
      bit (A.which m.rule) * total P Q R i j k (value ms) := by
  rw [total_congr P Q R hi hj hk (g := fun C => bit (A.which m.rule) * value ms C) ?_]
  · cases h : A.which m.rule <;> simp [bit]
    exact map_zero _
  intro C hl hc
  exact reflected_step ha hc (by omega)

theorem count {ms : List (Mark X Y Z)} (h : Laws ms)
    {i j k : ℕ} (hi : i < P.top) (hj : j < Q.top) (hk : k < R.top)
    (hd : i+j+k=ms.length) :
    total P Q R i j k (value ms) = bit (coeff (ms.map Mark.rule) i j k) := by
  induction ms generalizing i j k with
  | nil =>
    simp only [List.length_nil] at hd
    obtain ⟨rfl,rfl,rfl⟩ : i=0 ∧ j=0 ∧ k=0 := by omega
    rw [value,total_base]
    rfl
  | cons m ms ih =>
    simp only [List.length_cons] at hd
    rw [value,d,map_add,map_add,List.map_cons,coeff,bit_xor,bit_xor]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · cases i with
      | zero =>
        rw [total_dx_zero P Q R _ _ (anchor m * value ms)
          (fun _ _ => by rw [Pi.mul_apply,value_empty ms (by simp [Populated]),mul_zero])]
        rfl
      | succ i =>
        rw [total_dx_succ,bit_pick,Nat.add_sub_cancel]
        exact (total_reflect P Q R (by omega : i < P.top) hj hk actX h.x
          (by omega)).trans (congrArg (bit m.rule.1 * ·)
          (ih h.tail (by omega : i < P.top) hj hk (by omega)))
    · cases j with
      | zero =>
        rw [total_dy_zero P Q R _ _ (anchor m * value ms)
          (fun _ _ => by rw [Pi.mul_apply,value_empty ms (by simp [Populated]),mul_zero])]
        rfl
      | succ j =>
        rw [total_dy_succ,bit_pick,Nat.add_sub_cancel]
        exact (total_reflect P Q R hi (by omega : j < Q.top) hk actY h.y
          (by omega)).trans (congrArg (bit m.rule.2.1 * ·)
          (ih h.tail hi (by omega : j < Q.top) hk (by omega)))
    cases k with
    | zero =>
      rw [total_dz_zero P Q R _ _ (anchor m * value ms)
          (fun _ _ => by rw [Pi.mul_apply,value_empty ms (by simp [Populated]),mul_zero])]
      rfl
    | succ k =>
      rw [total_dz_succ,bit_pick,Nat.add_sub_cancel]
      exact (total_reflect P Q R hi hj (by omega : k < R.top) actZ h.z
        (by omega)).trans (congrArg (bit m.rule.2.2 * ·)
        (ih h.tail hi hj (by omega : k < R.top) (by omega)))

theorem contradiction_of_fixed {ms : List (Mark X Y Z)} (h : Laws ms)
    {i j k : ℕ} (hi : i < P.top) (hj : j < Q.top) (hk : k < R.top)
    (hd : i+j+k=ms.length) (hp : coeff (ms.map Mark.rule) i j k = true)
    (hf : ∀ x y z, x ≠ [] → y ≠ [] → z ≠ [] → P.good x → Q.good y → R.good z → ∃ m ∈ ms, ∃ b, Fixed m (x,y,z) b) :
    False := by
  have he := count P Q R h hi hj hk hd
  have hz : total P Q R i j k (value ms) = 0 := by
    apply total_zero P Q R hi hj hk
    intro x y z hx hy hz hx' hy' hz'
    obtain ⟨m,hm,b,hb⟩ := hf x y z (by intro he; simp [he] at hx)
      (by intro he; simp [he] at hy) (by intro he; simp [he] at hz) hx' hy' hz'
    exact value_zero hb hm (by simp only [degree]; omega)
  rw [hz,hp,show bit true = 1 from rfl] at he
  exact zero_ne_one he

end TensorFrontiers.TR19.Hopf
