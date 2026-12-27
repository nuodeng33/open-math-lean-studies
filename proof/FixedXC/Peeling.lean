module

public import FixedXC.Economy
public import FixedXC.Parameters
public import Mathlib.Data.Finset.Sort

/-! From one inexpensive set of rows to the entire matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC

variable {r n s N : ℕ} {J : Type}

def Model (M : Fin n → J → ℝ) (r : ℕ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∃ P : Fin n → Row r, ∀ j, ∃ c : Row r, ∀ i, M i j = eval (P i) c

def Piece (M : Fin n → J → ℝ) (s : ℕ) : Prop :=
  ∃ (k m : ℕ) (e : Fin k ↪ Fin n), 0 < k ∧ s*m ≤ k ∧ Width (M ∘ e) m

theorem pieceFrom {I : Type} [Fintype I] {M : Fin n → J → ℝ} {m : ℕ} (e : I → Fin n)
    (he : Function.Injective e) (hI : 0 < Fintype.card I) (hs : s*m ≤ Fintype.card I)
    (hw : Width (M ∘ e) m) : Piece M s := by
  let f := (Fintype.equivFin I).symm
  refine ⟨_,m, f.toEmbedding.trans ⟨e,he⟩,hI,hs,?_⟩
  obtain ⟨U,hU,h⟩ := hw
  refine ⟨U ∘ f, fun _ => hU _, fun j => ?_⟩
  obtain ⟨c,hc,hc'⟩ := h j
  exact ⟨c,hc,fun _ => hc' _⟩

lemma stitch {I T : Type} {M : Fin n → J → ℝ} {a b : ℕ}
    (f : I → Fin n) (g : T → Fin n) (cover : ∀ i, (∃ u, f u = i) ∨ ∃ v, g v = i)
    (hf : Width (M ∘ f) a) (hg : Width (M ∘ g) b) : Width M (a+b) := by
  obtain ⟨U,hu,hU⟩ := hf
  obtain ⟨V,hv,hV⟩ := hg
  have hpos (i) : ∃ z : I ⊕ T, Sum.elim f g z = i := by
    rcases cover i with ⟨u,h⟩ | ⟨v,h⟩
    · exact ⟨Sum.inl u,h⟩
    · exact ⟨Sum.inr v,h⟩
  choose z hz using hpos
  let W : I ⊕ T → Fin a ⊕ Fin b → ℝ := Sum.elim
    (fun i => Sum.elim (U i) (fun _ => 0)) (fun j => Sum.elim (fun _ => 0) (V j))
  have nn (i k) : 0 ≤ W i k := by
    cases i <;> cases k
    · exact hu _ _
    · exact le_rfl
    · exact le_rfl
    · exact hv _ _
  let D : Share.Dictionary (Fin n) (Fin a ⊕ Fin b) := ⟨W ∘ z,fun i => nn _⟩
  refine D.width (by simp) (fun j => ?_)
  obtain ⟨x,hx,he⟩ := hU j
  obtain ⟨y,hy,he'⟩ := hV j
  have rep (i : I ⊕ T) : M (Sum.elim f g i) j = ∑ k, W i k * Sum.elim x y k := by
    cases i with
    | inl u => simpa [W,Fintype.sum_sum_type] using he u
    | inr v => simpa [W,Fintype.sum_sum_type] using he' v
  exact ⟨Sum.elim x y, Sum.rec hx hy,fun i =>
    (congrArg (fun l => M l j) (hz i).symm).trans (rep (z i))⟩

lemma peel (h : ∀ n ≥ N, ∀ M : Fin n → J → ℝ, Model M r → Piece M s)
    (n : ℕ) (M : Fin n → J → ℝ) (hM : Model M r) :
    ∃ m, s*m ≤ n + s*N ∧ Width M m := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hN : N ≤ n
    · obtain ⟨k,m,e,hk,hm,hw⟩ := h n hN M hM
      let S := Finset.univ.image e
      let f := Sᶜ.orderEmbOfFin rfl
      have eq : Sᶜ.card + k = n := by
        have hh := Finset.card_compl_add_card S
        have hs : S.card = k := by simp [S,Finset.card_image_of_injective _ e.injective]
        rwa [hs,Fintype.card_fin] at hh
      have mod' : Model (M ∘ f) r := by
        obtain ⟨nn,P,hP⟩ := hM
        refine ⟨fun _ => nn _,P ∘ f,fun j => ?_⟩
        obtain ⟨c,hc⟩ := hP j
        exact ⟨c,fun _ => hc _⟩
      obtain ⟨a,ha,wa⟩ := ih Sᶜ.card (by omega) (M ∘ f) mod'
      have cov (i) : (∃ u, e u = i) ∨ ∃ v, f v = i := by
        by_cases hi : i ∈ S
        · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
          exact Or.inl ⟨u,hu⟩
        · right
          change i ∈ Set.range f
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_compl.mpr hi
      exact ⟨m+a,by rw [Nat.mul_add]; omega,stitch e f cov hw wa⟩
    · have hcost := Nat.mul_le_mul_left s (Nat.le_of_not_ge hN)
      refine ⟨n,by omega,fun i k => if i = k then 1 else 0, ?_,fun j => ?_⟩
      · intro i k
        by_cases e : i = k <;> simp [e]
      exact ⟨fun i => M i j, fun i => hM.1 i j,fun i => by simp [ite_mul]⟩

def Uniform (r s N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ (J : Type) (M : Fin n → J → ℝ), Model M r → ∃ m, s*m ≤ n ∧ Width M m

theorem uniform_of_piece
    (h : ∀ n ≥ N, ∀ (J : Type) (M : Fin n → J → ℝ), Model M r → Piece M (2*s)) :
    Uniform r s (2*s*N) := by
  intro n hn J M hM
  obtain ⟨m,hm,hw⟩ := peel (fun l hl => h l hl J) n M hM
  rw [mul_assoc 2 s m] at hm
  exact ⟨m,by omega,hw⟩

end FixedXC
