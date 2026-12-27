module

public import FixedXC.Reserve

/-! A common nonnegative dictionary for every nonnegative column in a
rapidly separated space. The chosen masks may vary with the column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {n t k r m : ℕ} {K : ℝ} {A : Fin n → Row r}

abbrev Code (t k r m : ℕ) := (Fin m × Pool t k r) ⊕ Base t r

theorem compressed (B : Bands n t k) (M : Masks t r m) (h : Rapid (K*K) A)
    (hr : 0 < r) (hm : 0 < m) (hK : 1 < K) (hs : 4*r ≤ K*K) (hd : 2*(r:ℝ)*r ≤ K) :
    ∃ D : Dictionary (Grid t k) (Code t k r m), ∀ c : Row r,
      (∀ x, 0 ≤ eval (B.rows A x) c) →
      D.Represents (fun x => eval (B.rows A x) c) := by
  classical
  obtain ⟨V,hV⟩ := pool B h hK
  obtain ⟨W,hW⟩ := base B h hK hs
  let masked (a : Fin m) := padded V (fun x : Grid t k => M.onBand a x.1 = true) id
  refine ⟨(family masked).join W, fun c hc => ?_⟩
  have hpos := zero_lt_one.trans hK
  obtain ⟨f,hf,hu⟩ := h.majors (one_lt_mul_of_lt_of_le hK hK.le) hr c
  let p i := f (B.left i)
  let q i := f (B.right i)
  let S := Finset.univ.filter (fun i => p i < q i)
  have hS : S.card ≤ r := Masks.changes B hf
  have select (b : Fin t) : ∃ a, b ∈ S →
      M.onBand a b = true ∧ ∀ i ∈ S, i ≠ b → M.onBand a i = false := by
    by_cases hh : b ∈ S
    · obtain ⟨a,ha⟩ := M.isolate S hS b hh
      exact ⟨a,fun _ => ha⟩
    · exact ⟨⟨0,hm⟩,fun he => False.elim (hh he)⟩
  choose a ha using select
  let F b := M.onBand (a b)
  let d := spent K S p q c F
  let T b := sent B A K b (p b) (q b) c (F b)
  let L (b : Fin t) (x : Grid t k) :=
    if x.1 = b then eval (B.rows A x) c - eval (B.rows A x) (d b) else 0
  have hT (b) (hb : b ∈ S) : (family masked).Represents (T b) := by
    apply represents_family masked (a b)
    exact padded_rep (hV c b _ _ (Finset.mem_filter.mp hb).2 (hu _) (hu _) (fun l => hc (b,l)))
      (fun x => M.onBand (a b) x.1 = true) id
  have hL (b) (hb : b ∈ Sᶜ) : W.Represents (L b) := by
    have hle : p b ≤ q b := hf (B.span b).le
    have heq : p b = q b := hle.eq_or_lt.resolve_right
      (fun he => Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    have hr' : Major (A (B.right b)) c (p b) := by rw [heq]; exact hu _
    exact hW c (d b) b _ (hu _) hr' (spent_le hpos hd hS b) (fun l => hc (b,l))
  have cover : (fun x => eval (B.rows A x) c) =
      (fun x => ∑ b ∈ S, T b x) + (fun x => ∑ b ∈ Sᶜ, L b x) := by
    funext x
    rw [Pi.add_apply]
    by_cases hx : x.1 ∈ S
    · have he : (∑ b ∈ S, T b x) = eval (B.rows A x) c :=
        sent_exact B A (m := F) (fun b hb => (ha b hb).1) (fun b hb => (ha b hb).2) x hx
      simp [he,L,hx]
    · have he : (∑ b ∈ S, T b x) = eval (B.rows A x) (d x.1) := spent_eq B A x hx
      simp [he,L,hx]
  rw [cover]
  exact (represents_sum _ _ _ hT).join_add (represents_sum _ _ _ hL)

def budget (t k r m : ℕ) :=
  m * (r*r * (k + t * ((1+r)+(1+r)))) + (t*r) * (1+r)

theorem code_card (t k r m : ℕ) : Fintype.card (Code t k r m) = budget t k r m := by
  simp [Code,Pool,Pairs,Base,Senders,Atom,budget]

theorem compress_width (B : Bands n t k) (M : Masks t r m) (h : Rapid (K*K) A)
    (hr : 0 < r) (hm : 0 < m) (hK : 1 < K) (hs : 4*r ≤ K*K) (hd : 2*(r:ℝ)*r ≤ K)
    {J : Type} (L : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ L i j)
    (he : ∀ j, ∃ c : Row r, ∀ i, L i j = eval (A i) c) :
    PolygonXC.Width (fun x : Grid t k => L (B.atRow x.1 x.2)) (budget t k r m) := by
  obtain ⟨D,hD⟩ := compressed B M h hr hm hK hs hd
  refine D.width (code_card _ _ _ _).le (fun j => ?_)
  obtain ⟨c,hc⟩ := he j
  simp only [hc]
  exact hD c (fun x => (hn _ j).trans_eq (hc _))

end FixedXC
