module

public import FixedXC.Signal

/-! One dictionary simultaneously represents all changes of dominant coordinate.
Masks control which other bands receive the reserved terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Share
open PolygonXC.Share.Dictionary

abbrev Senders (t k r : ℕ) := Fin k ⊕ Fin t × (Atom r ⊕ Atom r)
abbrev Pairs (r : ℕ) := Fin r × Fin r
abbrev Pool (t k r : ℕ) := Pairs r × Senders t k r

variable {n t k r : ℕ} {K : ℝ} {A : Fin n → Row r} (B : Bands n t k)

theorem pool (h : Rapid (K*K) A) (hp : 1 < K) :
    ∃ D : Dictionary (Grid t k) (Pool t k r), ∀ (c : Row r) (b : Fin t) (p q : Fin r),
      p < q → Major (A (B.left b)) c p → Major (A (B.right b)) c q →
      (∀ l, 0 ≤ eval (B.rows A (b,l)) c) → D.Represents (packet B A K b p q c) := by
  have make (z : Pairs r) : ∃ D : Dictionary (Grid t k) (Senders t k r),
      ∀ (c : Row r) (b : Fin t), z.1 < z.2 →
      Major (A (B.left b)) c z.1 → Major (A (B.right b)) c z.2 →
      (∀ l, 0 ≤ eval (B.rows A (b,l)) c) → D.Represents (packet B A K b z.1 z.2 c) := by
    by_cases hz : z.1 < z.2
    · obtain ⟨d⟩ := exists_label B h hp hz
      choose D hd using d.outside h (zero_lt_one.trans hp)
      refine ⟨d.template.join (family D), fun c b _ hl hr hn => ?_⟩
      have hrep := (d.copied c b hn).join_add (represents_family D b (hd b c hl hr))
      have he : (fun x => eval (d.copy b x) c) +
          (fun x => packet B A K b z.1 z.2 c x - eval (d.copy b x) c) =
          packet B A K b z.1 z.2 c := by
        funext x
        exact add_sub_cancel _ _
      rw [he] at hrep
      exact hrep
    · exact ⟨⟨fun _ _ => 0,fun _ _ => le_rfl⟩,fun _ _ hlt => False.elim (hz hlt)⟩
  choose D hd using make
  exact ⟨family D, fun c b p q hlt hl hr hn =>
    represents_family D (p,q) (hd (p,q) c b hlt hl hr hn)⟩

abbrev Base (t r : ℕ) := (Fin t × Fin r) × Atom r

theorem base (h : Rapid (K*K) A) (hp : 1 < K) (hk : 4*r ≤ K*K) :
    ∃ D : Dictionary (Grid t k) (Base t r), ∀ (c d : Row r) (b : Fin t) (p : Fin r),
      Major (A (B.left b)) c p → Major (A (B.right b)) c p →
      (∀ j, d j ≤ |c j|/2) → (∀ l, 0 ≤ eval (B.rows A (b,l)) c) →
      D.Represents (fun x => if x.1 = b then eval (B.rows A x) c - eval (B.rows A x) d else 0) := by
  choose D hd using B.stable_at h hp hk
  let R (z : Fin t × Fin r) := padded (D z.1 z.2) (fun x : Grid t k => x.1 = z.1) Prod.snd
  refine ⟨family R,fun c d b p hl hr hb hn => represents_family R (b,p) ?_⟩
  have he := padded_rep (hd b p c d hl hr hb hn) (fun x : Grid t k => x.1 = b) Prod.snd
  convert he using 1
  funext x
  by_cases hx : x.1 = b
  · rw [← hx]
  · simp [hx]

end FixedXC
