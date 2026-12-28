import CycleBase

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu.Renewal

variable {r n d : ℕ}

/-- Shifted cancellation on any subfamily of modes. -/
private theorem cancelOn (F : Modes r) (S : Finset (Fin r)) (v : Fin r → ℂ) (b : ℕ)
    (h : ∀ j < S.card, ∑ i ∈ S, v i * (F.a i)^(b+j) = 0) :
    ∀ i ∈ S, v i = 0 := by
  let w (z : ℂ) := ∑ i : Fin r, if z = F.a i then v i else 0
  have hw (j : Fin r) : w (F.a j) = v j := by
    simp [w, F.inj.eq_iff]
  have h0 : (0 : ℂ) ∉ S.image F.a := by
    intro he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact F.nz i hi
  have hz : ∀ j < (S.image F.a).card,
      ∑ z ∈ S.image F.a, w z * z^(b+j) = 0 := by
    intro j hj
    rw [card_image_of_injective _ F.inj] at hj
    rw [sum_image F.inj.injOn]
    simp_rw [hw]
    exact h j hj
  intro i hi
  exact (hw i).symm.trans
    (OrderWindow.shifted_injective _ h0 w b hz _ (mem_image_of_mem F.a hi))

/-- The r consecutive readings identify an arbitrary vector of weights. -/
private def windowMap (F : Modes r) (n : ℕ) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v j := ∑ i, v i * (F.a i)^(n+j.val)
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c v := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

private theorem window_injective (F : Modes r) (n : ℕ) :
    Function.Injective (windowMap F n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hz : ∀ j < (univ : Finset (Fin r)).card,
      ∑ i, v i * (F.a i)^(n+j) = 0 := by
    intro j hj
    rw [card_univ, Fintype.card_fin] at hj
    exact congrFun hv ⟨j,hj⟩
  exact funext fun i => cancelOn F univ v n hz i (mem_univ i)

/-- Once a weight vanishes, the remaining r-1 readings already suffice. -/
private theorem missing_mode (F : Modes r) (v : Fin r → ℂ)
    (h : ∀ j : ℕ, 0 < j → j < r → ∑ i, v i * (F.a i)^(n+j) = 0)
    (p : Fin r) (hp : v p = 0) :
    ∀ i, v i = 0 := by
  have hz : ∀ j < (univ.erase p).card,
      ∑ i ∈ univ.erase p, v i * (F.a i)^(n+1+j) = 0 := by
    intro j hj
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin] at hj
    rw [sum_erase_eq_sub (mem_univ p), hp, zero_mul, sub_zero, Nat.add_assoc]
    exact h (1+j) (by omega) (by omega)
  intro i
  by_cases he : i = p
  · exact he.symm ▸ hp
  · exact cancelOn F _ v (n+1) hz i (mem_erase.mpr ⟨he,mem_univ i⟩)

theorem live (F : Modes r) (hr : 2 ≤ r) (x : Profile r) (n : ℕ) :
    ∃ i < r, read F x (n+i) ≠ 0 := by
  by_contra! h
  let p : Fin r := ⟨0,by omega⟩
  have hz : windowMap F n x.val = 0 := funext fun i => h i.val i.isLt
  have he := window_injective F n (hz.trans (map_zero (windowMap F n)).symm)
  exact one_ne_zero ((x.property p rfl).symm.trans (congrFun he p))

/-- Every winner has full support. -/
theorem winner_nonzero (F : Modes r) (hr : 2 ≤ r) (x : Profile r)
    (h : Wins F x n) (i : Fin r) : x.val i ≠ 0 := by
  let p : Fin r := ⟨0,by omega⟩
  intro hi
  exact one_ne_zero ((x.property p rfl).symm.trans (missing_mode F x.val h i hi p))

private theorem winner_unique (F : Modes r) (hr : 2 ≤ r) (x y : Profile r)
    (hx : Wins F x n) (hy : Wins F y n) : x = y := by
  let p : Fin r := ⟨0,by omega⟩
  have hsub : ∀ j : ℕ, 0 < j → j < r →
      ∑ i, (x.val i-y.val i) * (F.a i)^(n+j) = 0 := by
    intro j hj hjr
    simp_rw [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr ((hx j hj hjr).trans (hy j hj hjr).symm)
  have hp : x.val p - y.val p = 0 := by
    rw [x.property p rfl, y.property p rfl, sub_self]
  exact Subtype.ext (funext fun i => sub_eq_zero.mp
    (missing_mode F (fun i => x.val i-y.val i) hsub p hp i))

/-- Solve for the unit first reading, then normalize the first weight. -/
theorem exists_winner (F : Modes r) (hr : 2 ≤ r) (n : ℕ) :
    ∃! x : Profile r, Wins F x n := by
  let p : Fin r := ⟨0,by omega⟩
  let e : Fin r → ℂ := fun i => if i.val = 0 then 1 else 0
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp (window_injective F n)) e
  have hz : ∀ j : ℕ, 0 < j → j < r →
      ∑ i, v i * (F.a i)^(n+j) = 0 := by
    intro j hj hjr
    exact (congrFun hv ⟨j,hjr⟩).trans (ite_eq_right hj.ne')
  have hp : v p ≠ 0 := by
    intro h0
    have hv0 : v = 0 := funext (missing_mode F v hz p h0)
    rw [hv0, map_zero] at hv
    exact zero_ne_one ((congrFun hv p).trans (ite_eq_left rfl))
  let x : Profile r := ⟨fun i => (v p)⁻¹ * v i, by
    intro i hi
    have he : i = p := Fin.ext hi
    exact he.symm ▸ inv_mul_cancel₀ hp⟩
  have hx : Wins F x n := by
    intro j hj hjr
    change ∑ i, ((v p)⁻¹ * v i) * (F.a i)^(n+j) = 0
    simp_rw [mul_assoc, ← mul_sum, hz j hj hjr, mul_zero]
  exact ⟨x, hx, fun y hy => winner_unique F hr y x hy hx⟩

/-- The normalized winner recurs exactly at common frequency powers. -/
theorem wins_again (F : Modes r) (hr : 2 ≤ r) (x : Profile r)
    (h : Wins F x n) (d : ℕ) : Wins F x (n+d) ↔ Returns F d := by
  let p : Fin r := ⟨0,by omega⟩
  have hs (j : ℕ) :
      read F x (n+d+j) = ∑ i, x.val i * (F.a i)^d * (F.a i)^(n+j) := by
    rw [show n+d+j = d+(n+j) by omega]
    simp only [read, pow_add, mul_assoc]
  constructor
  · intro h'
    let v : Fin r → ℂ := fun i => x.val i * ((F.a i)^d-(F.a p)^d)
    have hz : ∀ j : ℕ, 0 < j → j < r →
        ∑ i, v i * (F.a i)^(n+j) = 0 := by
      intro j hj hjr
      have hzero : (F.a p)^d * read F x (n+j) = 0 := by rw [h j hj hjr, mul_zero]
      calc
        _ = (∑ i, x.val i * (F.a i)^d * (F.a i)^(n+j)) -
            (F.a p)^d * read F x (n+j) := by
              rw [read, mul_sum, ← sum_sub_distrib]
              apply sum_congr rfl
              intro i _
              unfold v
              ring
        _ = _ := by rw [hzero, sub_zero, ← hs, h' j hj hjr]
    have hp : v p = 0 := by simp [v]
    have eq (i : Fin r) : (F.a i)^d = (F.a p)^d :=
      sub_eq_zero.mp ((mul_eq_zero.mp (missing_mode F v hz p hp i)).resolve_left
        (winner_nonzero F hr x h i))
    exact fun i j => (eq i).trans (eq j).symm
  · intro hret j hj hjr
    rw [hs]
    calc
      _ = (F.a p)^d * read F x (n+j) := by
        rw [read, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hret i p, mul_comm (x.val i), mul_assoc]
      _ = 0 := by rw [h j hj hjr, mul_zero]

end SpectralMenu.Renewal
end
