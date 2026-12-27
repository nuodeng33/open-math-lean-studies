module

public import FixedXC.Combine

/-! Subtracting the copied values on other bands. Each side of the
source needs only one coefficient per coordinate and a common remainder. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {r n t k : ℕ} {K : ℝ}

def reserve (K : ℝ) (r : ℕ) := (r : ℝ) / K

lemma correction {I : Type} (v : I → Row r) (y : I → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (u z : Row r) (hu : ∀ j, 0 < u j) (hz : ∀ j, 0 < z j)
    (p q : Fin r) (hK : 0 < K)
    (cap : ∀ i j, K * (v i j * env u z p q j) ≤ y i) :
    ∃ D : Dictionary I (Atom r), ∀ c : Row r, Major u c p → Major z c q →
      D.Represents (fun i => reserve K r * |c p| * y i - eval (v i) c) := by
  let b i := reserve K r * y i - ∑ j, v i j * env u z p q j
  have hb (i) : 0 ≤ b i := by
    refine sub_nonneg.mpr ?_
    calc
      _ ≤ ∑ _ : Fin r, y i / K := by
        refine Finset.sum_le_sum fun j _ => (le_div_iff₀ hK).mpr ?_
        rw [mul_comm]
        exact cap i j
      _ = reserve K r * y i := by simp [reserve]; ring
  refine ⟨cone b v hb hv, fun c hp hq => ?_⟩
  have ha (j) := sub_nonneg.mpr ((le_abs_self _).trans (env_bound hu hz hp hq j))
  refine cone_rep _ (abs_nonneg (c p)) ha (fun i => ?_)
  dsimp only [b,eval]
  simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  ring

variable {B : Bands n t k} {A : Fin n → Row r} {p q : Fin r}

def packet (B : Bands n t k) (A : Fin n → Row r) (K : ℝ) (b : Fin t)
    (p q : Fin r) (c : Row r) (x : Grid t k) : ℝ :=
  if x.1 < b then reserve K r * |c p| * B.rows A x p
  else if b < x.1 then reserve K r * |c q| * B.rows A x q
  else eval (B.rows A x) c

namespace Label

variable (d : Label B A K p q)

def copy (b : Fin t) (x : Grid t k) (j : Fin r) :=
  (d.w x / d.w (b,x.2)) * B.rows A (b,x.2) j

theorem copy_value (c : Row r) (b : Fin t) (x : Grid t k) :
    eval (d.copy b x) c = d.w x * (eval (B.rows A (b,x.2)) c / d.w (b,x.2)) := by
  simp only [eval,copy,mul_assoc,← Finset.mul_sum]
  ring

def template : Dictionary (Grid t k) (Fin k) where
  row x l := if l = x.2 then d.w x else 0
  nn x l := by split; exact (d.pos _).le; exact le_rfl

theorem copied (c : Row r) (b : Fin t) (hc : ∀ l, 0 ≤ eval (B.rows A (b,l)) c) :
    d.template.Represents (fun x => eval (d.copy b x) c) := by
  refine ⟨fun l => eval (B.rows A (b,l)) c / d.w (b,l),
    fun l => div_nonneg (hc _) (d.pos _).le, fun x => ?_⟩
  simp [template,ite_mul,d.copy_value]

include d in
theorem outside (h : Rapid (K*K) A) (hK : 0 < K) (b : Fin t) :
    ∃ D : Dictionary (Grid t k) (Atom r ⊕ Atom r), ∀ c : Row r,
      Major (A (B.left b)) c p → Major (A (B.right b)) c q →
      D.Represents (fun x => packet B A K b p q c x - eval (d.copy b x) c) := by
  have cn (x : Grid t k) (j) : 0 ≤ d.copy b x j :=
    (mul_pos (div_pos (d.pos _) (d.pos _)) (h.1 _ _)).le
  obtain ⟨D,hD⟩ := correction
    (fun x : {x : Grid t k // x.1 < b} => d.copy b x.val)
    (fun x => B.rows A x.val p) (fun _ => cn _) _ _ (h.1 (B.left b)) (h.1 (B.right b))
    p q hK (fun x j => d.lo _ _ x.property _ j)
  obtain ⟨E,hE⟩ := correction
    (fun x : {x : Grid t k // b < x.1} => d.copy b x.val)
    (fun x => B.rows A x.val q) (fun _ => cn _) _ _ (h.1 (B.right b)) (h.1 (B.left b))
    q p hK (fun x j => d.hi _ _ x.property _ j)
  let V : Dictionary (Grid t k) (Atom r) :=
    ⟨fun x a => if he : x.1 < b then D.row ⟨x,he⟩ a else 0,
      fun x a => by split; exact D.nn _ _; exact le_rfl⟩
  let W : Dictionary (Grid t k) (Atom r) :=
    ⟨fun x a => if he : b < x.1 then E.row ⟨x,he⟩ a else 0,
      fun x a => by split; exact E.nn _ _; exact le_rfl⟩
  refine ⟨V.join W,fun c hp hq => ?_⟩
  obtain ⟨a,ha,he⟩ := hD c hp hq
  obtain ⟨a',ha',he'⟩ := hE c hq hp
  refine ⟨Sum.elim a a',Sum.rec ha ha',fun x => ?_⟩
  rw [Fintype.sum_sum_type]
  rcases lt_trichotomy x.1 b with hl|heq|hr
  · simpa [packet,hl,not_lt.mpr hl.le,join,V,W] using he ⟨x,hl⟩
  · have same : d.copy b x = B.rows A x := by
      ext i
      have hxb : (b,x.2) = x := Prod.ext heq.symm rfl
      simp only [copy,hxb,div_self (d.pos _).ne',one_mul]
    simp [join,V,W,packet,heq,same]
  · simpa [packet,hr,not_lt.mpr hr.le,join,V,W] using he' ⟨x,hr⟩

end Label

end FixedXC
