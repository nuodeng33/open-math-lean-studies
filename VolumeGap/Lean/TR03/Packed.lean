module

public import TR03.Exact
public import TR03.Merging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounding the elementary ratio of the shifted core by merging
the actual spectral atoms of each group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [Fintype γ] [Fintype κ] [Fintype ν]

theorem rho_embed (e : γ ↪ ι) (l : ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card γ)
    (hp : Positive l) : rho univ j (l ∘ e) ≤ rho univ j l := by
  classical
  calc
    _ = rho (univ.map e) j l := by rw [rho,rho,elem_embedding,elem_embedding]
    _ ≤ _ := rho_subset hp (subset_univ _) (by rwa [card_map,card_univ])

theorem rho_groups (z : γ) (f : γ × κ → ℝ) (hf : Positive f) {j : ℕ}
    (hj : j ≤ Fintype.card κ) :
    rho univ j (fun b => ∑ u, f (u,b)) ≤ rho univ j f := by
  classical
  let e : κ ↪ γ × κ := ⟨fun b => (z,b),fun _ _ he => congrArg Prod.snd he⟩
  let s := univ.map e
  let t := (univ.erase z) ×ˢ (univ : Finset κ)
  let g (u : γ × κ) := ∑ v, f (v,u.2)
  have hm (i : γ × κ) : i ∈ s ↔ i.1 = z := by
    rcases i with ⟨i,b⟩
    constructor
    · intro hi
      obtain ⟨x,_,he⟩ := mem_map.mp hi
      exact (congrArg Prod.fst he).symm
    intro hi
    change i = z at hi
    subst i
    exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
  have ht (i : γ × κ) : i ∈ t ↔ i.1 ≠ z := by simp [t]
  have hd : Disjoint s t := disjoint_left.mpr fun i hi hi' => (ht i).mp hi' ((hm i).mp hi)
  have he : t ∪ s = univ := by ext i; rw [mem_union,ht,hm]; simp; exact Or.symm (Classical.em _)
  have hp : rho s j g ≤ rho (t ∪ s) j f := by
    refine rho_fold s t hd (fun i => (z,i.2)) (fun i _ => (hm _).mpr rfl)
      (by simpa [s] using hj) f g hf ?_
    rintro ⟨u,b⟩ hi
    have hu : u = z := (hm _).mp hi
    subst u
    dsimp only [g,t]
    rw [sum_product,← add_sum_erase univ _ (mem_univ z)]
    simp
  rw [he] at hp
  dsimp only [rho,s] at hp
  rw [elem_embedding,elem_embedding] at hp
  exact hp

def mass (l : Space γ κ ν → ℝ) (b : κ) := ∑ i, l (.inl (i,b))

omit [Fintype ν] in
theorem grouped_ratio (e : Space γ κ ν ≃ ι) (z : γ) {l : ι → ℝ}
    (hl : Positive l) {j : ℕ} (hj : j ≤ Fintype.card κ)
    {a : ℝ} (ha : 0 < a) (h : ∀ b, a ≤ mass (l ∘ e) b) :
    rho univ j (Flat.shifted z (l ∘ e) a) ≤ 2 * rho univ j l := by
  classical
  let f : γ × κ ↪ ι := ⟨fun p => e (.inl p), e.injective.comp Sum.inl_injective⟩
  have hf : Positive (l ∘ f) := fun i => hl (f i)
  have hm (b : κ) : Flat.topSpec z (l ∘ e) b ≤ mass (l ∘ e) b :=
    single_le_sum (f := fun i => l (f (i,b))) (fun i _ => (hf (i,b)).le) (mem_univ z)
  have hp : Positive (Flat.shifted z (l ∘ e) a) :=
    fun b => add_pos (hl (e (.inl (z,b)))) ha
  have hq : Positive (fun b => 2 * mass (l ∘ e) b) := by
    intro b
    exact mul_pos (by norm_num) (ha.trans_le (h b))
  have hu := rho_mono hp hq (fun i _ => by
    unfold Flat.shifted
    linarith only [hm i,h i]) j (by rwa [card_univ])
  rw [rho_smul _ _ _ (by norm_num : (0:ℝ) < 2)] at hu
  have hcard : j ≤ Fintype.card (γ × κ) := hj.trans
    (Fintype.card_le_of_injective (fun b : κ => (z,b)) (fun _ _ he => congrArg Prod.snd he))
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((rho_groups z _ hf hj).trans (rho_embed f l hcard hl)) (by norm_num))

end TR03
