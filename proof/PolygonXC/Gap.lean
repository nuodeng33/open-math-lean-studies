module

public import PolygonXC.Ray
import Mathlib.Data.Finset.Max

/-! Exterior slopes. Subtract the smallest endpoint slack of the selected
    blocks. A remaining line pivots at one endpoint, and one extra generator
    per endpoint suffices by the one-parameter ray lemma. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Blocks

open Share

variable {I K U : Type} [LinearOrder I] [LinearOrder K]
variable (p : Axis I) (q : Frame I K) (row : K × U → I)

/-- The right endpoint is used when the slope is above a block. -/
private def anchor (a : K × Bool) : I :=
  if a.2 then q.R a.1 2 else q.L a.1 2

private def drift (a : K × Bool) (u : K × U) : ℝ :=
  if a.2 then p.x (anchor q a) - p.x (row u) else p.x (row u) - p.x (anchor q a)

private def amount (a : K × Bool) (l : Lines p.x p.y) : ℝ :=
  if a.2 then l.1.1 - p.s (anchor q a) else p.s (anchor q a) - l.1.1

private theorem rotate_line (a : K × Bool) (l : Lines p.x p.y) (u : K × U) :
    lowerSlack p.x p.y (row u) l =
      p.d (row u) (anchor q a) + amount p q a l * drift p q row a u +
        lowerSlack p.x p.y (anchor q a) l := by
  rcases a with ⟨i,_|_⟩ <;>
    simp [amount, drift, anchor, lowerSlack, lineVal, Axis.d] <;> ring

private theorem endpoint_side (hr : ∀ u, q.Has u.1 (row u)) (l : Lines p.x p.y)
    (hgap : ¬ ∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)) (i : K) :
    ∃ b : Bool, 0 ≤ amount p q (i,b) l ∧ ∀ j, 0 ≤ drift p q row (i,b) (i,j) := by
  rcases le_or_gt l.1.1 (p.s (q.R i 2)) with h | h
  · have h' : l.1.1 ≤ p.s (q.L i 2) :=
      (lt_of_not_ge fun hle => hgap ⟨i,hle,h⟩).le
    exact ⟨false,sub_nonneg.mpr h', fun j => sub_nonneg.mpr (p.mx.monotone (hr (i,j)).1)⟩
  · exact ⟨true,sub_nonneg.mpr h.le, fun j =>
      sub_nonneg.mpr (p.mx.monotone (hr (i,j)).2)⟩

variable [Fintype K]

/-- An endpoint of smallest relevant slack is sufficient, even if some
    interior indices of the original chain were skipped. -/
private theorem pivot [Nonempty K] (hr : ∀ u, q.Has u.1 (row u)) (l : Lines p.x p.y)
    (hgap : ¬ ∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)) :
    ∃ a : K × Bool, 0 ≤ amount p q a l ∧
      ∀ u, 0 ≤ p.d (row u) (anchor q a) + amount p q a l * drift p q row a u := by
  choose b h₁ h₂ using endpoint_side p q row hr l hgap
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => lowerSlack p.x p.y (anchor q (i,b i)) l) Finset.univ_nonempty
  refine ⟨(i,b i),h₁ i,?_⟩
  rintro ⟨j,u⟩
  have hloc := add_nonneg (p.nn (row (j,u)) (anchor q (j,b j))) (mul_nonneg (h₁ j) (h₂ j u))
  have hm := hi j (Finset.mem_univ j)
  linarith only [hloc, hm, rotate_line p q row (i,b i) l (j,u),
    rotate_line p q row (j,b j) l (j,u)]

omit [Fintype K] in
private theorem anchor_column {G : Type} [Fintype G] (D : Dictionary (K × U) G)
    (hD : ∀ l : Lines p.x p.y, (∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)) →
      D.Represents (fun u => lowerSlack p.x p.y (row u) l)) (a : K × Bool) :
    D.Represents (fun u => p.d (row u) (anchor q a)) := by
  let z := anchor q a
  have hz : q.Has a.1 z := by
    rcases a with ⟨i,_|_⟩
    · exact q.low i
    · exact q.high i
  let r := (p.s z, p.s z * p.x z - p.y z)
  have he (v : I) : lineVal p.x p.y v r = p.d v z := by
    unfold lineVal Axis.d r
    dsimp only
    ring
  let l : Lines p.x p.y := ⟨r,fun v => (he v).symm ▸ p.nn v z⟩
  have h := hD l ⟨a.1,p.ms.monotone hz.1,p.ms.monotone hz.2⟩
  convert h using 1
  exact funext (fun u => (he (row u)).symm)

variable [Fintype U]

/-- Three residual coordinates, two exterior directions per block and one
    shared column for each label, plus one global constant column. -/
theorem compact_width (α : K × U → ℝ) (hr : ∀ u, q.Has u.1 (row u))
    (ha : Scales p q row α) {N : ℕ}
    (hN : Fintype.card U + 5 * Fintype.card K + 1 ≤ N) :
    Width (fun u l => lowerSlack p.x p.y (row u) l) N := by
  obtain ⟨D,hconst,hD⟩ := compact_interior p q row α hr ha
  choose w hnn hw using fun a : K × Bool =>
    extend_ray (fun u => p.d (row u) (anchor q a)) (drift p q row a) (fun _ => p.nn _ _)
  let F : Dictionary (K × U) (K × Bool) := ⟨fun u a => w a u, fun u a => hnn a u⟩
  refine (D.join F).width ?_ (fun l => ?_)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_bool]
    omega
  by_cases h : ∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)
  · exact (hD l h).left F
  rcases isEmpty_or_nonempty K with hK | hK
  · have he : (fun u => lowerSlack p.x p.y (row u) l) = 0 :=
      funext (fun u => isEmptyElim u.1)
    rw [he]
    exact Dictionary.represents_zero _
  obtain ⟨a,ht,hn⟩ := pivot p q row hr l h
  obtain ⟨c,d,hc,hd,he⟩ := hw a (amount p q a l) ht hn
  have hu := (anchor_column p q row D hD a).left F
  have hv := (single F a).right D
  have hu' := combine hu hv hc hd
  have ht' := (hconst _ (l.2 (anchor q a))).left F
  have hsum := combine hu' ht' zero_le_one zero_le_one
  convert hsum using 1
  funext u
  dsimp only [F]
  rw [one_mul, one_mul, ← he]
  exact rotate_line p q row a l u

end PolygonXC.Blocks
