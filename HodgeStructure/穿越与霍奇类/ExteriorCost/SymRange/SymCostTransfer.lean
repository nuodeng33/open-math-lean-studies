import SymCostBand

namespace SymCost

open Finset

variable {n t A B r k b s q : ℕ} {P : Finset (Fin n)}

theorem row_light {x : Vec n} (h : WeylRow b x) : Light b x := by
  refine ⟨?_,h.2⟩
  intro i
  rcases h.1 i with he|he <;> rw [he] <;> norm_num

theorem list_mass {u : ℕ} (f : Fin u → Vec n) (i : Fin n) :
    cost (List.ofFn f) i = mass univ f i := by
  simp [cost,List.map_ofFn,List.sum_ofFn,mass]

theorem add_large (h : WeylWitness P b (r-s) (k-s)) (hs : s ≤ r) (hk : s ≤ k) :
    Supplies b P r s k := by
  obtain ⟨u,f,hu,hf,he⟩ := h
  refine ⟨List.ofFn f,List.replicate s (vector P),?_,vector_light P s,by simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact row_light (hf i)
  · rw [List.length_replicate,List.length_ofFn]
    omega
  · intro i
    rw [list_mass,he,cost_replicate,Nat.cast_sub hs]
    by_cases hi : i ∈ P <;> simp [hi,vector]
    ring

theorem all_widths (hA : #P=A+t) (hB : #Pᶜ=B+t) (ha : 0<A) (hb : 0<B)
    (ht : 0<t) (hw : n.choose t ≤ b) (hT : Threshold n t b) (hs : s ≤ r) :
    Supplies b P r s (r+2*q) ↔ RectCap.balance A B t (r-s) q := by
  have hq : r+2*q-s = r-s+2*q := by omega
  constructor
  · intro h
    have hi := many_necessary hT hA hB ha hs h
    rw [hq] at hi
    exact (band_exact ha hb).mp hi
  · intro h
    apply add_large _ hs (by omega)
    exact build_weyl hA hB ha hb ht hw h (by omega)

theorem sign_replacement (hA : #P=A+t) (hB : #Pᶜ=B+t) (ha : 0<A) (hb : 0<B)
    (ht : 0<t) (hw : n.choose t ≤ b) (hT : Threshold n t b) (hs : s ≤ r) :
    Supplies b P r s (r+2*q) ↔ WeylWitness P b (r-s) (r-s+2*q) := by
  constructor
  · intro h
    exact build_weyl hA hB ha hb ht hw
      ((all_widths hA hB ha hb ht hw hT hs).mp h) le_rfl
  · intro h
    apply add_large _ hs (by omega)
    rw [show r+2*q-s = r-s+2*q by omega]
    exact h

theorem continuous_ten {P : Finset (Fin 10)} (hp : #P=5)
    (hb : 45 ≤ b) (hc : b ≤ 119) (hs : s ≤ r) :
    Supplies b P r s (r+2*q) ↔ RectCap.price (r-s)+s ≤ r+2*q := by
  have hT : Threshold 10 2 b := ⟨hc.trans_lt (by decide),fun _ =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) (by decide)⟩
  have hn : #Pᶜ=5 := by rw [card_compl,Fintype.card_fin,hp]
  rw [sign_replacement (A:=3) (B:=3) hp hn (by decide) (by decide) (by decide)
      ((show Nat.choose 10 2 ≤ 45 by decide).trans hb) hT hs,ten_double_exact hp hb hc]
  omega

theorem continuous_pair (hB : 0<B) (ha : #P=2) (hb : #Pᶜ=B+1)
    (hw : n ≤ b) (hT : Threshold n 1 b) (hs : s ≤ r) :
    Supplies b P r s (r+2*q) ↔ (r-s)-(r-s)/(B+1) ≤ q := by
  rw [all_widths (A:=1) ha hb (by decide) hB (by decide) (by simpa using hw) hT hs]
  exact one_pair_capacity hB _ _

end SymCost
