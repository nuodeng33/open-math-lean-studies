module

public import LogRank.PairedTests

/-! The communicating tree supplies paired tests where the
coordinates selecting both parties form a singleton at every
cell of the chosen color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

open LogRankConjecture

def UnitFit (f : X → Y → Bool) (b : Bool) (m : ℕ) :=
  ∃ (U : X → Fin m → Bool) (V : Y → Fin m → Bool),
    ∀ x y, colorMatrix f b x y = ∑ i, bit (U x i) * bit (V y i)

theorem unit_join {g : Bool → X → Y → Bool} (h : ∀ s, UnitFit (g s) b m)
    (a : X → Bool → Bool) (c : Y → Bool → Bool) (f : X → Y → Bool)
    (he : ∀ x y, colorMatrix f b x y =
      ∑ s, bit (a x s) * bit (c y s) * colorMatrix (g s) b x y) :
    UnitFit f b (m * 2) := by
  choose U V hV using h
  let e : Fin (m*2) ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨fun x i => a x (e i).1 && U (e i).1 x (e i).2,
    fun y i => c y (e i).1 && V (e i).1 y (e i).2,fun x y => ?_⟩
  rw [he]
  symm
  refine (Fintype.sum_equiv e _
    (fun u => bit (a x u.1 && U u.1 x u.2) * bit (c y u.1 && V u.1 y u.2))
    (fun _ => rfl)).trans ?_
  have hm (s t : Bool) : bit (s && t) = bit s * bit t := by cases s <;> cases t <;> simp [bit]
  rw [Fintype.sum_prod_type]
  simp only [hV,mul_sum,hm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

theorem units (P : Protocol X Y) (b : Bool) (hd : P.depth ≤ d) :
    UnitFit P.eval b (2^d) := by
  induction P generalizing d with
  | leaf t =>
    let z : Fin (2^d) := ⟨0,Nat.two_pow_pos d⟩
    refine ⟨fun _ i => decide (i = z),fun _ _ => decide (t = b),fun x y => ?_⟩
    simp [bit,Protocol.eval]
  | sendLeft p next ih =>
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d =>
      simp only [Protocol.depth] at hd
      have hu (i : Bool) : UnitFit (next i).eval b (2^d) := ih i (by cases i <;> omega)
      rw [pow_succ]
      refine unit_join hu (fun x i => decide (p x = i)) (fun _ _ => true) _ fun x y => ?_
      cases h : p x <;> simp [Protocol.eval,h,bit]
  | sendRight p next ih =>
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d =>
      simp only [Protocol.depth] at hd
      have hu (i : Bool) : UnitFit (next i).eval b (2^d) := ih i (by cases i <;> omega)
      rw [pow_succ]
      refine unit_join hu (fun _ _ => true) (fun y i => decide (p y = i)) _ fun x y => ?_
      cases h : p y <;> simp [Protocol.eval,h,bit]

theorem UnitFit.paired [Fintype X] [Fintype Y] (h : UnitFit f b m) :
    ∃ (U : X → Fin m → Bool) (V : Y → Fin m → Bool),
      Fit f b U V ∧ Dim (together f b U V) 1 := by
  obtain ⟨U,V,he⟩ := h
  refine ⟨U,V,⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => zero_le_one,fun x y => ?_⟩,?_⟩
  · rw [he]
    simp [score]
  intro D hD
  obtain ⟨z,_,hz⟩ := hD fun _ => true
  have hp (i : Fin m) : 0 ≤ bit (U z.val.1 i) * bit (V z.val.2 i) := by
    unfold bit
    split <;> split <;> norm_num
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _ => hp i)
  rw [← he,colorMatrix_apply,ite_eq_left z.property] at hu
  have hd : ∑ i ∈ D, bit (U z.val.1 i) * bit (V z.val.2 i) = ∑ _i ∈ D, (1:ℝ) :=
    sum_congr rfl fun i hi => by rw [(hz i hi).1,(hz i hi).2]; simp [bit]
  rw [hd,sum_const,nsmul_eq_mul,mul_one] at hu
  exact_mod_cast hu

end LogRank.Literals
