module

public import WitnessCodes.Rank
public import Mathlib.Data.Sym.Card

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

variable {h r : ℕ} {p : Fin r → Edge h} {a b c : Fin h}
  {F E : Finset (Fin r)} {i : Fin r}

def shape (p : Fin r → Edge h) : Sym (Edge h) r :=
  ⟨univ.val.map p,by simp⟩

lemma count_eq (p : Fin r → Edge h) (v : Edge h) :
    Multiset.count v (shape p).val = Fintype.card {i // p i = v} := by
  rw [shape,Multiset.count_map,Fintype.card_subtype]
  change ({i | v = p i} : Finset (Fin r)).card = _
  simp only [eq_comm]

lemma same_shape {q : Fin r → Edge h} (eq : shape p = shape q) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, p (σ i) = q i := by
  classical
  have he (v : Edge h) : Fintype.card {i // q i = v} = Fintype.card {i // p i = v} := by
    rw [←count_eq,←count_eq,eq]
  let e := fun v => Fintype.equivOfCardEq (he v)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

lemma shape_bound (h : ℕ) : Fintype.card (Sym (Edge h) (h^2)) ≤ 4^(h^2) := by
  rw [Sym.card_sym_eq_choose,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.choose_le_two_pow ..).trans
  rw [show (4:ℕ) = 2^2 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rw [sq];omega)

/-- Choose all edge shapes before seeing the terminal values.
Only the ordered slots are retained. Their labels are not counted. -/
theorem forms (h : ℕ) (pos : 0 < h) :
    ∃ S : Finset (Fin (h^2) → Edge h), S.card ≤ 4^(h^2) ∧
      ∀ p : Fin (h^2) → Edge h, ∃ q ∈ S, ∃ σ : Equiv.Perm (Fin (h^2)), ∀ i, p (σ i) = q i := by
  classical
  let : NeZero h := ⟨pos.ne'⟩
  let pick := Function.invFun (shape (r := h^2) (h := h))
  refine ⟨univ.image pick,card_image_le.trans ?_,fun p =>
    ⟨pick (shape p),mem_image_of_mem _ (mem_univ _),same_shape ?_⟩⟩
  · rw [card_univ]
    exact shape_bound h
  exact (Function.invFun_eq ⟨p,rfl⟩).symm

end
end MultiplicationBudget.WitnessCodes
