module

public import LogRank.RootTableLineTest

/-! A constant table violates the test using a rank-one replacement and the zero correction on the full set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

omit [Fintype I] in
theorem monochrome [Nonempty X] [Nonempty Y]
    (hq : 3072 ≤ q) (hk : 512 ≤ k)
    {a : ℝ} (hf : ∀ x y, Paths.signed f x y = a) :
    ¬ Resistant f b q k u := by
  rintro ⟨I,_,z,T,j,_,hT,_,hv,hz,_,hb⟩
  obtain ⟨d,hd,hd'⟩ := hz.probe a hf
  let W := StatePick.view z T
  let w := W.Oᵀ *ᵥ d
  have hw : w ⬝ᵥ w ≤ 1 := (rotate d d W.O W.left).trans_le hd
  have hz' (y : Y) (hy : y ∈ T) : mode z T y ⬝ᵥ w = a :=
    (rotate _ _ W.O W.left).trans (hd' y hy)
  have lv : 1 ≤ value z T := hz.low hT
  obtain ⟨h₁,h₂⟩ := line_cost (a := RootPrice.roots W) hw lv
  let P := fun _ : Fin 1 => line w
  have hrel : linked (line w) P := by simp [linked,P]
  have he : 6*(1+((0:ℕ):ℝ)) ≤ (1/512)*(q:ℝ) := by
    have hh : (3072:ℝ) ≤ q := by exact_mod_cast hq
    norm_num
    linarith
  have hq' (i : I) : mean (fun x => P x i ⬝ᵥ P x i) ≤ 1 := by
    have hu : w i*w i ≤ 1 := (single_le_sum (f := fun i => w i*w i)
      (fun i _ => mul_self_nonneg _) (mem_univ i)).trans hw
    simpa only [P,line,of_apply,dotProduct,Fintype.sum_unique,PairLaw.const] using hu

  obtain ⟨x,hx⟩ := hb P P (line w) 0 (1/512) 1 1 he hrel
    (on_line f a hf w hz' (j+b)) zero_lt_one (Or.inr (by
      rw [one_mul]
      exact PairLaw.cap fun _ => h₁)) zero_le_one (by norm_num) hq' (by
      rw [one_mul]
      exact PairLaw.cap fun _ => h₂) (fun _ _ => le_rfl)
  have hh := hx T Subset.rfl hT (by simp) (fun _ _ => 0)
  have haa : a^2 = 1 := by
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    rw [← hf x₀ y₀,Angle.sign_square]
  have hu : Moment.avg T (pays z T (P x) 1 (fun _ _ => 0)) ≤ 1 := by
    apply le_trans _ (Moment.avg_const hT 1).le
    exact Moment.avg_mono fun y hy => le_of_eq (by
      rw [show P x = line w from rfl,zero_price hy,hz' y hy,haa])
  have hk' : (512:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hh,hu,hv,hk']

end LogRank.RootTable
