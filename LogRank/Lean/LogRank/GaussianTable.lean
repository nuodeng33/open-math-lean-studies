module

public import LogRank.GaussianScales

/-! A scale with small aggregate change for any Boolean table, any two
priors on its axes and an arbitrary moment order. Costs are the exact
Gaussian interpolation costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {q : Y → ℝ} {n : ℕ} {u e : ℝ}

def StableAt (z : X → I → ℝ) (v : Y → I → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (a b e : ℝ) (d : ℕ) (L : Matrix X X ℝ) :=
  ∃ A B, Fit z a (Matrix.of z) A ∧ Fit z b (Matrix.of z) B ∧
    let x := signCost z v a A d
    let y := signCost z v b B d
    (∀ i j, 1 ≤ x i j ∧ x i j ≤ y i j) ∧
    avg p q y ≤ (1+e) * avg p q x ∧
    shiftCost p q L x ^ 2 ≤ 9 * e * (avg p q x)^2

theorem stable_step {v : Y → I → ℝ} {z : X → I → ℝ} {f : X → Y → Bool}
    {A B : X → Matrix X I ℝ} {L : Matrix X X ℝ} {d : ℕ}
    (he : ∀ x y, z x ⬝ᵥ v y = Paths.signed f x y)
    (hv : ∀ y, v y ⬝ᵥ v y ≤ (bitMatrix f).rank + (1:ℝ))
    (hp : Paths.Mass p) (hq : Paths.Mass q) (hb : 0 < b) (hab : b < a)
    (h : Bridge p (d*delta a b) z L)
    (ha : Fit z a (Matrix.of z) A) (h' : Fit z b (Matrix.of z) B)
    (hg : avg p q (signCost z v b B d) ≤ (1+e) * avg p q (signCost z v a A d)) :
    StableAt z v p q a b e d L := by
  have hx := sign_bounds he hv (hb.trans hab) ha
  have hm := (mean_bounds hp hq (fun i j => hx i j d)).1
  refine ⟨A,B,ha,h',?_,hg,?_⟩
  · intro i j
    refine ⟨(hx i j d).1,pow_le_pow_left₀ ?_ (h'.compare ha hb.le hab i (v j)) d⟩
    exact (sq_nonneg _).trans (ha.cost_floor (hb.trans hab).le i (v j))
  have hi := h.labels hb.le hab hp.1 h' ha hq.1 v
  apply le_trans hi
  dsimp only [signCost] at *
  linarith only [mul_le_mul_of_nonneg_left hg (zero_le_one.trans hm)]

theorem sign_transport (f : X → Y → Bool) :
    ∃ (z : X → Fin (Paths.signed f).rank → ℝ)
      (v : Y → Fin (Paths.signed f).rank → ℝ),
    (Paths.signed f).rank ≤ (bitMatrix f).rank+1 ∧
    (∀ x, z x ⬝ᵥ z x ≤ (bitMatrix f).rank + (1:ℝ)) ∧
    (∀ y, v y ⬝ᵥ v y ≤ (bitMatrix f).rank + (1:ℝ)) ∧
    (∀ x y, z x ⬝ᵥ v y = Paths.signed f x y) ∧
    ∀ (p : X → ℝ) (q : Y → ℝ), Paths.Mass p → Paths.Mass q →
    ∀ (d n : ℕ) (u e : ℝ), 0 < u → 0 ≤ e →
    (1+((bitMatrix f).rank + (1:ℝ))/u)^d < (1+e)^n →
    ∃ (i : ℕ) (L : Matrix X X ℝ), i < n ∧
      (∀ x, ∑ k, (L x k)^2 = p x) ∧ (∀ k, ∑ x, (L x k)^2 = p k) ∧
      let b := mesh u n i
      let a := mesh u n (i+1)
      u ≤ b ∧ b < a ∧ a ≤ 2*u ∧ delta a b ≤ 4*n*u ∧
      Bridge p (d*delta a b) z L ∧ StableAt z v p q a b e d L := by
  obtain ⟨z,v,hz,hv,he⟩ := bit_chart f
  refine ⟨z,v,Paths.signed_rank f,hz,hv,he,?_⟩
  intro p q hp hq d n u e hu he' hb
  choose A hA using fun i => self_fit z (hu.trans_le (mesh_floor hu i n))
  let g i := avg p q (signCost z v (mesh u n i) (A i) d)
  have hg (i) : 1 ≤ g i ∧ g i ≤ (1+((bitMatrix f).rank + (1:ℝ))/(mesh u n i))^d :=
    mean_bounds hp hq (fun x y =>
      sign_bounds he hv (hu.trans_le (mesh_floor hu i n)) (hA i) x y d)
  have hg0 : g 0 ≤ (1+((bitMatrix f).rank + (1:ℝ))/u)^d := by
    exact (hg 0).2.trans_eq (by simp [mesh])
  obtain ⟨i,hi,hab,hg',_,hcap⟩ := scale_choice he' hu hb hg0 (hg n).1
  obtain ⟨L,hL⟩ := choose_bridge (d := d) hu hi p z
  exact ⟨i,L,hi,hL.rows hp.1,hL.cols hp.1,mesh_floor hu i n,hab,mesh_cap hu hi,hcap,
    hL,stable_step he hv hp hq (hu.trans_le (mesh_floor hu i n)) hab hL (hA _) (hA _) hg'⟩

end LogRank.Angle
