module

public import FixedXC.Stable
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! Finite nonnegative dictionaries and sums of their represented columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {I G J : Type} {r : ℕ}

lemma represents_sum [Fintype G] (D : Dictionary I G) (S : Finset J)
    (f : J → I → ℝ) (hf : ∀ j ∈ S, D.Represents (f j)) :
    D.Represents (fun i => ∑ j ∈ S, f j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => le_rfl,fun i => by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u,hu,he⟩ := hf a (Finset.mem_insert_self a S)
    obtain ⟨v,hv,hf'⟩ := ih (fun j h => hf j (Finset.mem_insert_of_mem h))
    refine ⟨fun k => u k + v k,fun k => add_nonneg (hu k) (hv k),fun i => ?_⟩
    dsimp only at hf' ⊢
    rw [Finset.sum_insert ha,he,hf']
    simp only [mul_add,Finset.sum_add_distrib]

def padded (D : Dictionary I G) (P : J → Prop) [DecidablePred P] (g : J → I) :
    Dictionary J G where
  row i j := if P i then D.row (g i) j else 0
  nn i j := by split; exact D.nn _ _; exact le_rfl

lemma padded_rep [Fintype G] {D : Dictionary I G} {f : I → ℝ} (h : D.Represents f)
    (P : J → Prop) [DecidablePred P] (g : J → I) :
    (padded D P g).Represents (fun i => if P i then f (g i) else 0) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,fun i => ?_⟩
  by_cases hi : P i
  · simpa [padded,hi] using he (g i)
  · simp [padded,hi]

abbrev Atom (r : ℕ) := Unit ⊕ Fin r

def cone (b : I → ℝ) (v : I → Row r) (hb : ∀ i, 0 ≤ b i) (hv : ∀ i j, 0 ≤ v i j) :
    Dictionary I (Atom r) where
  row i := Sum.elim (fun _ => b i) (v i)
  nn i := Sum.rec (fun _ => hb i) (hv i)

lemma cone_rep {b : I → ℝ} {v : I → Row r} {hb : ∀ i, 0 ≤ b i} {hv : ∀ i j, 0 ≤ v i j}
    (f : I → ℝ) {a : ℝ} (ha : 0 ≤ a) {c : Row r} (hc : ∀ j, 0 ≤ c j)
    (he : ∀ i, f i = b i * a + ∑ j, v i j * c j) :
    (cone b v hb hv).Represents f := by
  refine ⟨Sum.elim (fun _ => a) c,Sum.rec (fun _ => ha) hc,fun i => ?_⟩
  rw [Fintype.sum_sum_type]
  simpa [cone] using he i

namespace Bands

variable {n t k : ℕ} (B : Bands n t k) {A : Fin n → Row r} {K : ℝ}
  (h : Rapid (K*K) A) (hp : 1 < K) (hk : 4*r ≤ K*K)

include h hp hk in
theorem stable_at (i : Fin t) (p : Fin r) :
    ∃ D : Dictionary (Fin k) (Atom r), ∀ c d : Row r,
      Major (A (B.left i)) c p → Major (A (B.right i)) c p →
      (∀ j, d j ≤ |c j|/2) → (∀ l, 0 ≤ eval (B.rows A (i,l)) c) →
      D.Represents (fun l => eval (B.rows A (i,l)) c - eval (B.rows A (i,l)) d) := by
  let u := A (B.left i)
  let v := A (B.right i)
  let w l := B.rows A (i,l)
  have hwp (l j) : 0 < w l j := h.1 _ _
  have hkp := zero_lt_one.trans hp
  have hpos := mul_pos hkp hkp
  have small (l) : ∑ j, w l j * rest u v p j ≤ w l p / 4 :=
    (h.between hpos (B.before i l) (B.after i l)).small hpos hk (h.1 _) (hwp _) p
  have hkept (l) : 0 ≤ kept (w l) u v p := by unfold kept; linarith only [small l]
  refine ⟨cone (fun l => kept (w l) u v p) w hkept (fun l j => (hwp l j).le),
    fun c d hl hr hd he => ?_⟩
  by_cases h₀ : Nonempty (Fin k)
  · obtain ⟨l⟩ := h₀
    have hc := major_nonneg (h.1 _) (h.1 _) (hwp l) hl hr (small l) (he l)
    exact cone_rep _ hc (pay_nonneg (h.1 _) (h.1 _) hl hr hc hd)
      (fun m => stable_identity (w m) u v c d p)
  · exact ⟨0, fun _ => le_rfl, fun i => False.elim (h₀ ⟨i⟩)⟩

end Bands

end FixedXC
