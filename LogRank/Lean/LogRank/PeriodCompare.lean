module

public import LogRank.PeriodMixing

/-! The test response changes little after the walk is averaged on the subgroup. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

theorem charge_small {m : ℕ} (h : 4096 * t * m ≤ 2^(2*n)) :
    (t:ℝ) * ((1/2:ℝ)^(2*n) * m) ≤ (1/64:ℝ)^2 := by
  have hu : (4096:ℝ) * t * m ≤ (2:ℝ)^(2*n) := by exact_mod_cast h
  rw [div_pow,one_pow]
  have he : (t:ℝ) * (1/2^(2*n) * m) = t * (m:ℝ) / 2^(2*n) := by ring
  rw [he,div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem walk_compare [Nonempty I] (hG : Spread.Binary G) (h : Signs χ)
    (hb : Balanced χ H U) {F : G → Matrix J J ℝ} (hf : ∀ y, Contractive (F y))
    (hs : S.Nonempty) (hd : Fintype.card G ≤ t * S.card)
    (ht : 4096 * t * Fintype.card J ≤ 2^(2*n)) {v : G → J → ℝ}
    (hv : ∀ y ∈ S, en (v y) ≤ 1) :
    read S v (walk U n F) 0 ≤ read S v (smooth (points H) (walk U n F)) 0 + 1/64 := by
  let R := remainder U H F n
  let g (y : G) := response (R y) (v y)
  have he (y : G) (hy : y ∈ S) : (g y)^2 ≤ squareSize (R y) :=
    (response_sq (hv y hy)).trans (size_test _ (hv y hy))
  have hh := avg_part hs hd (f := fun y => squareSize (R y)) (fun _ => size_nn _)
  have ha := (avg_square hs g).trans ((avg_mono he).trans
    (hh.trans ((mul_le_mul_of_nonneg_left (mean_bill hG h hb hf n) (Nat.cast_nonneg t)).trans
      (charge_small ht))))
  have hu : avg S g ≤ (1:ℝ)/64 :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ha
  simp only [read,add_zero]
  rw [← sub_le_iff_le_add',← avg_sub]
  simpa only [g,R,remainder,response_sub] using hu

theorem common_periods [Nonempty I] [Nonempty J] (hG : Spread.Binary G) (h : Signs χ)
    {F : G → Matrix J J ℝ} (hf : ∀ y, Contractive (F y)) (he : ∀ y, (F y)ᵀ = F y)
    {B : Finset G} (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hs : S.Nonempty) (hd : Fintype.card G ≤ t * S.card)
    (ht : 4096 * t * Fintype.card J ≤ 2^(2*2^k)) {v : G → J → ℝ}
    (hv : ∀ y ∈ S, en (v y) ≤ 1) :
    ∃ (H : AddSubgroup G) (U : Finset G),
      Fintype.card G ≤ 2^(2*(1+n*sampleSize (2^k))) * (points H).card ∧
      U.Nonempty ∧ read S v (smooth B F) 0 ≤
        read S v (smooth (points H) (walk U (2^k) (smooth B F))) 0 + 1/32 := by
  have hh : 2*t*Fintype.card J ≤ 2^(2*2^k) := le_trans (by gcongr;norm_num) ht
  obtain ⟨A,hc,ha⟩ := periods hG he hf hb hn hs hd hh hv
  have ha' : Fintype.card G ≤ 2^(1+n*sampleSize (2^k))*A.card := by
    rw [pow_add,pow_one,pow_mul];exact hc
  obtain ⟨K,V,hk,hu,_,hbal,hp⟩ := balance hG h ha' (P := Quasi S v (smooth B F) k) ha
  have h₀ := walk_probe hu hp (2^k) 0
  have h₁ : ∀ z, Contractive (smooth B F z) := fun z =>
    mean_short hb (fun x _ => hf (z+x))
  have h₂ := walk_compare hG h hbal h₁ hs hd ht hv
  refine ⟨K,V,hk,hu,?_⟩
  have h₃ : (↑(2^k:ℕ):ℝ) * (2 * delta k) = 1/1024 := by
    unfold delta;field_simp;ring
  linarith only [h₀,h₂,h₃]

end LogRank.Periods
