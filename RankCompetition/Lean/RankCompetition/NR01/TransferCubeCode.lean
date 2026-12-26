module

public import RankCompetition.NR01.TransferCubeMax

/-! If every ordered pair can be distinguished, each representative
must also occur in its reverse orientation. Otherwise the other
representatives already encode the whole set in too few bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {F : V → I → ℝ} {W : Finset V}
  {a b : K → I} {S T : Finset K} {x y : V} {k : K}

def sees (F : V → I → ℝ) (W : Finset V) (a b : K → I) (k : K) (x y : V) :=
  x ∈ hit F W (a k) ∧ y ∈ hit F W (b k)

def Directed (F : V → I → ℝ) (W : Finset V) (a b : K → I) :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ k, Edge F W (a k) (b k) ∧ sees F W a b k x y

def Marks (F : V → I → ℝ) (W : Finset V) (a b : K → I) (S : Finset K) :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ k ∈ S, sees F W a b k x y ∨ sees F W a b k y x

omit [Fintype I] [DecidableEq K] in
lemma Pack.code (p : Pack F W a b S) (ht : T ⊆ S) (h : Marks F W a b T) :
    W.card ≤ 2^T.card := by
  let g := fun x : W => fun i : T => decide (x.val ∈ hit F W (a i.val))
  have hi : Function.Injective g := by
    intro x y he
    by_contra hn
    obtain ⟨k,hk,hx⟩ := h _ x.property _ y.property (fun e => hn (Subtype.ext e))
    have hd := (p.edge k (ht hk)).disjoint
    have h₁ : x.val ∈ hit F W (a k) ↔ y.val ∈ hit F W (a k) := by
      simpa only [g,decide_eq_decide] using congrFun he ⟨k,hk⟩
    rcases hx with ⟨h₂,h₃⟩|⟨h₂,h₃⟩
    · exact disjoint_left.mp hd (h₁.mp h₂) h₃
    exact disjoint_left.mp hd (h₁.mpr h₂) h₃
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective _ hi

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
lemma Directed.marks (h : Directed F W a b) (hc : Covers F W a b S) :
    Marks F W a b S := by
  intro x hx y hy hne
  obtain ⟨i,hi,h₁,h₂⟩ := h _ hx _ hy hne
  obtain ⟨j,hj,h₃|h₃⟩ := hc i hi
  · exact ⟨j,hj,Or.inl ⟨h₃.1 ▸ h₁,h₃.2 ▸ h₂⟩⟩
  exact ⟨j,hj,Or.inr ⟨h₃.2 ▸ h₂,h₃.1 ▸ h₁⟩⟩

omit [Fintype I] in
lemma Pack.can_erase (p : Pack F W a b S) (h : Directed F W a b) (hc : Covers F W a b S)
    (hk : k ∈ S) (hr : ∀ l, ¬Reversed F W a b l k) :
    Marks F W a b (S.erase k) := by
  intro x hx y hy hne
  by_contra hnot
  have forward (u v : V) (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v)
      (hn : ¬∃ l ∈ S.erase k, sees F W a b l u v ∨ sees F W a b l v u) :
      sees F W a b k u v := by
    obtain ⟨i,hi,h₁,h₂⟩ := h _ hu _ hv huv
    obtain ⟨j,hj,h₃⟩ := hc i hi
    rcases h₃ with h₃|h₃
    · have he : sees F W a b j u v := ⟨h₃.1 ▸ h₁,h₃.2 ▸ h₂⟩
      by_cases h : j = k
      · exact h ▸ he
      exact (hn ⟨j,mem_erase.mpr ⟨h,hj⟩,Or.inl he⟩).elim
    have he : j ≠ k := fun e => hr i (e ▸ h₃)
    exact (hn ⟨j,mem_erase.mpr ⟨he,hj⟩,Or.inr ⟨h₃.2 ▸ h₂,h₃.1 ▸ h₁⟩⟩).elim
  have hu := forward _ _ hx hy hne hnot
  have hv := forward _ _ hy hx hne.symm (by simpa only [or_comm] using hnot)
  exact disjoint_left.mp (p.edge _ hk).disjoint hu.1 hv.2

theorem Pack.reverse (p : Pack F W a b S) (h : Directed F W a b) (hc : Covers F W a b S)
    (hd : Large F W) (hk : k ∈ S) : ∃ l, Reversed F W a b l k := by
  by_contra! he
  have hp := p.code (erase_subset _ _) (p.can_erase h hc hk he)
  have hs := p.size hd
  have hu := card_pos.mpr (show S.Nonempty from ⟨k,hk⟩)
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (S.erase k).card + 2 ≤ dim F W by rw [card_erase_of_mem hk];omega)
  rw [pow_add] at ht
  have hh := hd.count
  omega

end RankCompetition.NR01.Transfer.SpanCuts.Cube
