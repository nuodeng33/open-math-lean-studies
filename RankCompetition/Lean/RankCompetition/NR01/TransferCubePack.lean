module

public import RankCompetition.NR01.TransferCubeRestrict

/-! A collection of distinct unordered cuts has at most the
dimension minus one members above the three-quarter threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {F : V → I → ℝ} {W : Finset V}
  {a b : K → I} {S : Finset K} {t q : I} {x : K}

def sides (a b : K → I) (x : K) : Finset I := {a x,b x}

def Different (F : V → I → ℝ) (W : Finset V) (a b : K → I) (x y : K) :=
  ∀ i ∈ sides a b x, ∀ j ∈ sides a b y, hit F W i ≠ hit F W j

structure Pack (F : V → I → ℝ) (W : Finset V) (a b : K → I) (S : Finset K) : Prop where
  edge : ∀ x ∈ S, Edge F W (a x) (b x)
  diff : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Different F W a b x y

omit [Fintype I] [DecidableEq K] in
lemma Edge.side (h : Edge F W (a x) (b x)) (i) (hi : i ∈ sides a b x) :
    ∃ j, Edge F W i j := by
  rcases mem_insert.mp hi with he|he
  · exact ⟨_,he.symm ▸ h⟩
  rw [mem_singleton.mp he]
  exact ⟨_,h.swap⟩

lemma Pack.drop (p : Pack F W a b S) (h : Large F W) (hx : x ∈ S)
    (ht : t ∈ sides a b x) (e : Edge F W t q) (hs : W.card ≤ 2*(emptyAt F W t).card) :
    Pack F (emptyAt F W t) a b (S.erase x) ∧ Large F (emptyAt F W t) := by
  obtain ⟨hd,hw⟩ := h.restrict e.first hs
  have hv (y) (hy : y ∈ S.erase x) (i) (hi : i ∈ sides a b y) :
      live F (emptyAt F W t) i := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨j,hj⟩ := (p.edge y hy).side i hi
    exact h.survive e hj.first (p.diff _ hy _ hx hne _ hi _ ht)
  have hc (y) (hy : y ∈ S.erase x) : Edge F (emptyAt F W t) (a y) (b y) :=
    ⟨hv y hy _ (by simp [sides]),hv y hy _ (by simp [sides]),
      fun _ hz => (p.edge y (mem_erase.mp hy).2).apart _ (mem_filter.mp hz).1⟩
  refine ⟨⟨hc,?_⟩,hd⟩
  intro y hy z hz hne i hi j hj he
  obtain ⟨j',hej⟩ := (p.edge _ (mem_erase.mp hz).2).side j hj
  have he' : hit F W i = hit F W j := by
    rcases mem_insert.mp hi with e₁|e₁
    · subst i
      exact h.lift e.first hd hw (p.edge _ (mem_erase.mp hy).2) hej (hc y hy) (hv _ hz _ hj) he
    have e₁ := mem_singleton.mp e₁
    subst i
    exact h.lift e.first hd hw (p.edge _ (mem_erase.mp hy).2).swap hej
      (hc y hy).swap (hv _ hz _ hj) he
  exact p.diff _ (mem_erase.mp hy).2 _ (mem_erase.mp hz).2 hne _ hi _ hj he'

theorem Pack.size (p : Pack F W a b S) (h : Large F W) :
    S.card + 1 ≤ dim F W := by
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact dim_pos h.nz h.ne
    have hh (t q : I) (ht : t ∈ sides a b x) (e : Edge F W t q)
        (hs : W.card ≤ 2*(emptyAt F W t).card) : S.card + 1 ≤ dim F W := by
      obtain ⟨p',h'⟩ := p.drop h hx ht e hs
      have hu := ih _ (erase_ssubset hx) p' h'
      have hd := e.first.less
      rw [card_erase_of_mem hx] at hu
      omega
    rcases (p.edge x hx).choose with he|he
    · exact hh _ _ (by simp [sides]) (p.edge x hx) he
    exact hh _ _ (by simp [sides]) (p.edge x hx).swap he

end RankCompetition.NR01.Transfer.SpanCuts.Cube
