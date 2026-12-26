module

public import RA18.SparseSplitRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Every selection is compared to its collapsed image. If two labels
collapse, the selected matrix has deficient rank before movement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Split
open Matrix Finset Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset (Option ι)} {i : ι}

theorem at_zero (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (h : Fin r → ℝ) (hinj : Set.InjOn (old i) S) (x : Fin r → ℝ) :
    gap (rows A i h 0) (budget w i) S x = gap A w (S.image (old i)) x := by
  rw [gap,gap,cost_rows,sum_image hinj]
  simp [row_eq]

theorem collapsed (hm : Minimum A w) (h : Fin r → ℝ) (hc : S.card = r)
    (hn : ¬ Set.InjOn (old i) S) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Protected (rows A i h s) (budget w i) S none := by
  have hlt : (S.image (old i)).card < r := by
    rw [← hc]
    exact lt_of_le_of_ne card_image_le (mt card_image_iff.mp hn)
  obtain ⟨x,hx,he⟩ := small_cut A hlt
  have hz : gap (rows A i h 0) (budget w i) S x < 0 := by
    have hv (a) (ha : a ∈ S) : (rows A i h 0 *ᵥ x) a = 0 := by
      rw [row_eq,he _ (mem_image_of_mem _ ha),mul_zero,zero_mul,zero_add]
    rw [gap,cost_rows,sum_eq_zero (fun a ha => by rw [hv a ha,zero_pow (by decide : 2 ≠ 0)])]
    simpa using cost_pos hm.full hm.pos hx
  exact (negative_near (gap_cont A w i h S x) hz).mono fun _ hneg => negative_protected hneg _

theorem unchosen (hm : Minimum A w) (h : Fin r → ℝ) (hc : S.card = r)
    (hinj : Set.InjOn (old i) S) (hn : i ∉ S.image (old i)) (s : ℝ) :
    Protected (rows A i h s) (budget w i) S none := by
  obtain ⟨x,hx,hg⟩ := hm.lost (S.image (old i)) ((card_image_iff.mpr hinj).trans hc)
  refine ⟨x,hx,?_,Or.inr (Or.inl (fun ha => hn (mem_image.mpr ⟨none,ha,rfl⟩)))⟩
  have he (a) (ha : a ∈ S) : (rows A i h s *ᵥ x) a = (A *ᵥ x) (old i a) := by
    have hu : old i a ≠ i := fun hy => hn (mem_image.mpr ⟨a,ha,hy⟩)
    rw [row_eq,sign_zero hu,zero_mul,zero_mul,add_zero]
  rw [gap,cost_rows,sum_congr rfl (fun a ha => congrArg (fun y : ℝ => y^2) (he a ha))]
  rw [gap,sum_image hinj] at hg
  linarith only [hg,mul_nonneg (mul_nonneg (hm.pos i).le (sq_nonneg s)) (sq_nonneg (h ⬝ᵥ x))]

theorem one_copy (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (h : Fin r → ℝ)
    (hinj : Set.InjOn (old i) S) {a : Option ι} (ha : a ∈ S) (hi : old i a = i)
    (s : ℝ) (x : Fin r → ℝ) :
    gap (rows A i h s) (budget w i) S x =
      moved A w (S.image (old i)) i h (signAt i a*s) x := by
  let f := fun b => ((rows A i h s *ᵥ x) b)^2
  let g := fun b => ((A *ᵥ x) (old i b))^2
  have he : (∑ b ∈ S.erase a, f b) = ∑ b ∈ S.erase a, g b := by
    refine sum_congr rfl fun b hb => ?_
    have hn : old i b ≠ i := fun h' => (mem_erase.mp hb).1
      (hinj (mem_erase.mp hb).2 ha (h'.trans hi.symm))
    simp only [f,g,row_eq,sign_zero hn,zero_mul,add_zero]
  rw [gap,moved,gap,cost_rows,sum_image hinj,
    ← sum_erase_add _ f ha,← sum_erase_add _ g ha,he]
  simp only [f,g,row_eq,hi,mul_pow,sign_sq hi,one_mul]
  ring_nf
  rw [sign_sq hi,one_mul]

end RA18.Weight.Split
