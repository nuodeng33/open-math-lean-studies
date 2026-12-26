module

public import RankCompetition.NR01.TransferDirections
public import RankCompetition.NR01.TransferTiles

/-! A six-position pencil of chords of an odd regular polygon must be
parallel, hence all three chords have the same product of endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {p q : Fin 3 → Fin n} {a b : Fin r}

lemma root_direction (x y : Fin n) :
    root y - root x = -(root x * root y) * conj (root y - root x) := by
  have he (i : Fin n) : root i * conj (root i) = 1 := by
    rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one (is_root i)
      (Nat.zero_lt_of_lt i.isLt).ne']
    simp
  rw [map_sub]
  linear_combination root x * he y - root y * he x

lemma same_key {x y z w : Fin n} {t : ℝ} (hxy : x ≠ y)
    (he : root y - root x = t • (root w - root z)) :
    root x * root y = root z * root w := by
  have hs : conj (root y - root x) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr ((root_inj _).ne hxy.symm))
  apply mul_right_cancel₀ hs
  calc
    _ = -(root y - root x) := by linear_combination root_direction x y
    _ = _ := by
      rw [he,Complex.real_smul,map_mul,Complex.conj_ofReal]
      have hd := root_direction z w
      linear_combination -(t:ℂ)*hd

lemma pencil_infty (ho : _root_.Odd n) (hp : Function.Injective p) (hq : Function.Injective q)
    (hs : ∀ i j, p i ≠ q j) {t : ℝ}
    (h : ∀ i, ∃ k : ℝ, root (q 0) - t • root (p 0) =
      (1-t) • root (p i) + k • (root (q i)-root (p i))) :
    t = 1 := by
  let C := fun i => (⟨root (p i),root (q i),is_root _,is_root _,
    (root_inj n).ne (hs _ _)⟩ : Chord n)
  have hh (i j) (hij : i ≠ j) (z : ℂ) (hi : (C i).IsEndpoint z) :
      ¬(C j).IsEndpoint z := by
    change z = root (p i) ∨ z = root (q i) at hi
    change ¬(z = root (p j) ∨ z = root (q j))
    rintro (h₀|h₀) <;> rcases hi with h₁|h₁ <;>
      have e := root_inj n (h₁.symm.trans h₀) <;>
      first | exact hij (hp e) | exact hij (hq e) | exact hs _ _ e | exact hs _ _ e.symm
  by_contra hn
  have hne : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let z := (1-t)⁻¹ • (root (q 0)-t • root (p 0))
  have hz (i : Fin 3) : z ∈ (C i).carrier := by
    obtain ⟨k,hk⟩ := h i
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(1-t)⁻¹*k,?_⟩
    change AffineMap.lineMap (root (p i)) (root (q i)) _ = z
    unfold z
    rw [hk,smul_add,inv_smul_smul₀ hne,smul_smul,AffineMap.lineMap_apply_module]
    module
  exact Chord.not_concurrent (C := C 0) (D := C 1) (E := C 2) ho
    (hh _ _ (by decide)) (hh _ _ (by decide)) (hh _ _ (by decide)) ⟨z,hz _,hz _,hz _⟩

lemma Masks.pencil_keys (hm : Masks u v A) (hn : 3 ≤ n) (ho : _root_.Odd n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hp : Function.Injective p) (hq : Function.Injective q) (hs : ∀ i j, p i ≠ q j)
    (h : Pencil A p q a b) (i j : Fin 3) :
    root (p i) * root (q i) = root (p j) * root (q j) := by
  obtain ⟨t,ht⟩ := hm.pencil hn he hp (fun k => hs k k) h
  have e := pencil_infty ho hp hq hs ht
  simp only [e,one_smul,sub_self,zero_smul,zero_add] at ht
  have h₀ (k : Fin 3) : root (p 0)*root (q 0) = root (p k)*root (q k) := by
    obtain ⟨t',h'⟩ := ht k
    exact same_key (hs _ _) h'
  exact (h₀ i).symm.trans (h₀ j)

lemma odd_square_inj (ho : _root_.Odd n) {x y : Fin n}
    (h : root x ^ 2 = root y ^ 2) : x = y := by
  obtain ⟨k,hk⟩ := ho
  have hx := (congrArg (fun m : ℕ => root x ^ m) hk.symm).trans (is_root x)
  have hy := (congrArg (fun m : ℕ => root y ^ m) hk.symm).trans (is_root y)
  rw [pow_succ,pow_mul,h] at hx
  rw [pow_succ,pow_mul] at hy
  apply root_inj n
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hx) (hx.trans hy.symm)

lemma no_square_keys (ho : _root_.Odd n) {x y z w : Fin n}
    (h : root x * root z = root y * root w)
    (k : root x * root y = root z * root w) : y = z := by
  have hx : root x ≠ 0 := by
    intro e
    have he := is_root x
    rw [e,zero_pow ho.pos.ne'] at he
    exact zero_ne_one he
  apply odd_square_inj ho
  apply mul_left_cancel₀ hx
  linear_combination root y * k - root z * h

end RankCompetition.NR01.Transfer
