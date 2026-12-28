module

public import LogRank.ProductDrop

/-! Normalize each nonnegative outer product. A column of the
factorization can vanish without either input set being empty. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

structure Pieces (F : Matrix X Y ℝ) (n : ℕ) where
  L : Fin n → X → ℝ
  R : Fin n → Y → ℝ
  left : ∀ j x, L j x ∈ Set.Icc (0:ℝ) 1
  right : ∀ j y, R j y ∈ Set.Icc (0:ℝ) 1
  sum : ∀ x y, F x y = ∑ j, L j x * R j y

omit [Fintype Y] in
theorem normalize [Nonempty X] {a : X → ℝ} {b : Y → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (h : ∀ x y, a x * b y ≤ 1) :
    ∃ (l : X → ℝ) (r : Y → ℝ), (∀ x, l x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ y, r y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x y, a x*b y=l x*r y := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ a univ_nonempty
  rcases (ha u).eq_or_lt with h₀|hp
  · refine ⟨fun _ => 0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ => ⟨le_rfl,zero_le_one⟩,fun x y => ?_⟩
    rw [le_antisymm ((hu x (mem_univ _)).trans h₀.ge) (ha x),zero_mul,zero_mul]
  exact ⟨fun x => a x / a u,fun y => a u*b y,fun x => ⟨div_nonneg (ha x) hp.le,
    div_le_one_of_le₀ (hu x (mem_univ _)) hp.le⟩,fun y => ⟨mul_nonneg hp.le (hb y),h _ _⟩,
    fun x y => by field_simp⟩

omit [Fintype Y] in
theorem pieces [Nonempty X] (hf : ∀ x y, F x y ≤ 1) (hw : Width F n) :
    Nonempty (Pieces F n) := by
  obtain ⟨a,b,ha,hb,he⟩ := width_witness hw
  have hh (j : Fin n) (x y) : a x j*b y j ≤ 1 := by
    apply le_trans _ (hf x y)
    rw [he]
    exact single_le_sum (f := fun j => a x j*b y j)
      (fun _ _ => mul_nonneg (ha _ _) (hb _ _)) (mem_univ j)
  choose l r hl hr hv using fun j => normalize (fun x => ha x j) (fun y => hb y j) (hh j)
  exact ⟨⟨l,r,hl,hr,fun x y => (he x y).trans (sum_congr rfl fun j _ => hv j x y)⟩⟩

theorem avg_of_mix (w : I → ℝ) (P : I → X → ℝ) (L : X → ℝ) :
    avg (mix w P) L = avg w (fun i => avg (P i) L) := by
  simp only [avg,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem avg_sum (w : I → ℝ) (u : I → J → ℝ) :
    avg w (fun i => ∑ j, u i j) = ∑ j, avg w (fun i => u i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_range {p' : X → ℝ} (hp : Paths.Mass p) (h : ∀ x, p' x ∈ Set.Icc (0:ℝ) 1) :
    avg p p' ∈ Set.Icc (0:ℝ) 1 :=
  ⟨avg_nn hp fun x => (h x).1,(avg_mono hp (fun x => (h x).2)).trans_eq (avg_const hp 1)⟩

theorem Pieces.mean (E : Pieces F n) (p : X → ℝ) (q : Y → ℝ) :
    pair F p q = ∑ i, avg p (E.L i)*avg q (E.R i) := by
  unfold pair
  have he x : avg q (F x) = ∑ i, E.L i x * avg q (E.R i) := by
    rw [show F x = fun y => ∑ i, E.L i x*E.R i y from funext (E.sum x),avg_sum]
    exact sum_congr rfl fun i _ => avg_scale _ _ _
  simp only [he]
  rw [avg_sum]
  exact sum_congr rfl fun i _ => avg_right _ _ _

end LogRank.Saddle
