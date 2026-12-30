import KSFullFilter

namespace KSSpectrum

variable {K I M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [Fintype I]
variable (R : I → Module.End K M)
variable (sq : ∀ i x, R i (R i x) = x)
variable (comm : ∀ i j x, R i (R j x) = R j (R i x))
variable (r : ℕ) (P : Module.End K M)
variable (pp : ∀ x, P (P x) = (r:K) • P x)
variable (post : ∀ x, band R (P x) = (2 * (Fintype.card I:K) - 4) • P x)
variable (pre : ∀ x, P (band R x) = (2 * (Fintype.card I:K) - 4) • P x)

include pre in
theorem invisible {x : M} (h : P x = 0) (rs : List K) :
    poly (P + band R) rs x = poly (band R) rs x ∧ P (poly (band R) rs x) = 0 := by
  induction rs with
  | nil => exact ⟨rfl,h⟩
  | cons a rs ih =>
    rw [poly_cons,poly_cons,ih.1]
    constructor
    · rw [LinearMap.add_apply,ih.2,zero_add]
    · rw [map_sub,pre,map_smul,ih.2,smul_zero,smul_zero,sub_self]

include pp post in
theorem visible (x : M) : (P + band R) (P x) = slope K r (Fintype.card I) • P x := by
  rw [LinearMap.add_apply,pp,post,←add_smul,slope,add_sub_assoc]

include sq comm pp post pre in
/-- A sum of commuting involutions carries an unknown scaled projection.
The band eigenvalue on the signal is known, and the complementary
spectrum is bounded purely by the number of involutions. -/
theorem isolate [DecidableEq I] [CharZero K] (x : M) :
    (r:K) • poly (P + band R) (roots K (Fintype.card I)) x =
      value (slope K r (Fintype.card I)) (roots K (Fintype.card I)) • P x := by
  have h : P ((r:K) • x - P x) = 0 := by rw [map_sub,map_smul,pp,sub_self]
  have a := (invisible R P pre h (roots K (Fintype.card I))).1.trans (vanish R sq comm _)
  rw [map_sub,map_smul,sub_eq_zero,eval _ (P x) _ (visible R r P pp post x)] at a
  exact a

def normalize (K : Type*) [Field K] (r m : ℕ) := 2 * value (slope K r m) (roots K m)

theorem normalize_ne [CharZero K] (r m : ℕ) (hr : 4 < r) : normalize K r m ≠ 0 :=
  mul_ne_zero (by norm_num) (separated _ _ hr)

theorem transport (f g : Module.End K M) (S : M → Prop)
    (sub : ∀ x y, S x → S y → S (x-y)) (smul : ∀ t : K, ∀ x, S x → S (t • x))
    (pres : ∀ x, S x → S (g x)) (eq : ∀ x, S x → f x = g x)
    (x : M) (hx : S x) (rs : List K) :
    poly f rs x = poly g rs x ∧ S (poly g rs x) := by
  induction rs with
  | nil => exact ⟨rfl,hx⟩
  | cons a rs ih =>
    rw [poly_cons,poly_cons,ih.1,eq _ ih.2]
    exact ⟨rfl,sub _ _ (pres _ ih.2) (smul _ _ ih.2)⟩

end KSSpectrum
