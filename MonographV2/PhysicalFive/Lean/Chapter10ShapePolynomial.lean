module

public import StructureCompetition.Physical45.FiveFrechet
public import StructureCompetition.Physical45.FiveCached

/-! Numerators of the four shape observables, translated by their common
value before differentiation. Clearing one ordered gap suffices here. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open RawPolynomial MvPolynomial

def baseEntry (i : Fin 4) : ℤ :=
  if i.val = 0 then -1 else if i.val = 1 then 1 else if i.val = 2 then 0 else -1

theorem baseEntry_real (i : Fin 4) : (baseEntry i : ℝ) = centralShape i := by
  fin_cases i <;> norm_num [baseEntry, centralShape]

def shapeNum (d : Ordered) (i : Fin 4) : ℝ :=
  lowOrd d (4-i.val) - gapOrd d * centralShape i

theorem shapeNum_eq {d : Ordered} (hd : ascending d) (i : Fin 4) :
    shapeNum d i = gapOrd d * (shape 0 (Marks45.forget d) i - centralShape i) := by
  simp only [shapeNum, (cleared_factors d hd (4-i.val)).1, mul_sub, packed_shape, lo]

def shapePoly (i : Fin 4) : Poly :=
  X .q * garm (X .half) (fun j => X (.shared j)) (fun j => X (.left j)) (X .p) (4-i.val) -
  X .p * garm (X .half) (fun j => X (.shared j)) (fun j => X (.right j)) (X .q) (4-i.val) -
  (X .q - X .p) * C (baseEntry i)

section Mapping
variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
private theorem mapH (w : Fin 11 → A) (n : ℕ) : f (growH w n)=growH (f ∘ w) n := by
 simp [growH,apply_ite f]
private theorem mapT (w : Fin 11 → A) (n : ℕ) : f (growT w n)=growT (f ∘ w) n := by
 simp [growT,apply_ite f,map_ofNat]
private theorem mapN (w : Fin 11 → A) (l : Fin 13 → A) (n : ℕ) : f (growN w l n)=growN (f ∘ w) (f ∘ l) n := by
 simp [growN,apply_ite f]
private theorem mapM (half : A) (w : Fin 11 → A) (l : Fin 13 → A) (n : ℕ) : f (growM half w l n)=growM (f half) (f ∘ w) (f ∘ l) n := by
 simp [growM,apply_ite f,map_ofNat]
private theorem mapMulN (w : Fin 11 → A) (l : Fin 13 → A) (g : ℕ → A) (n : ℕ) :
 f (gmulN w l g n)=gmulN (f ∘ w) (f ∘ l) (f ∘ g) n := by simp [gmulN,apply_ite f]
private theorem mapMulM (half : A) (w : Fin 11 → A) (l : Fin 13 → A) (g : ℕ → A) (n : ℕ) :
 f (gmulM half w l g n)=gmulM (f half) (f ∘ w) (f ∘ l) (f ∘ g) n := by simp [gmulM,apply_ite f,map_ofNat]
private theorem mapSide (w : Fin 11 → A) (l : Fin 13 → A) (n : ℕ) :
 f (gside w l n)=gside (f ∘ w) (f ∘ l) n := by simp [gside,mapH,mapT,apply_ite f]
private theorem mapArm (half : A) (w : Fin 11 → A) (l : Fin 13 → A) (v : A) (n : ℕ) :
 f (garm half w l v n)=garm (f half) (f ∘ w) (f ∘ l) (f v) n := by
 simp only [garm,map_add,map_mul,mapMulN,mapMulM,mapSide]
 rw [show f ∘ growN w l = growN (f ∘ w) (f ∘ l) from funext (mapN f w l),
    show f ∘ growM half w l = growM (f half) (f ∘ w) (f ∘ l) from funext (mapM f half w l)]
 rfl
end Mapping

def shapeValue {A : Type*} [CommRing A] (x : Input → A) (i : Fin 4) : A :=
  x .q * garm (x .half) (fun j => x (.shared j)) (fun j => x (.left j)) (x .p) (4-i.val) -
  x .p * garm (x .half) (fun j => x (.shared j)) (fun j => x (.right j)) (x .q) (4-i.val) -
  (x .q - x .p) * (baseEntry i : A)

theorem shapeValue_eval {A : Type*} [CommRing A] (x : Input → A) (i : Fin 4) :
    eval₂ (Int.castRingHom A) x (shapePoly i) = shapeValue x i := by
  let f := eval₂Hom (Int.castRingHom A) x
  change f (shapePoly i) = _
  unfold shapePoly
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, mapArm, mapArm, map_sub]
  simp [f, Function.comp_def, shapeValue]

theorem shape_real (d : Ordered) (i : Fin 4) :
    eval₂ (Int.castRingHom ℝ) (values d (nil fiveTarget 0)) (shapePoly i) = shapeNum d i := by
  rw [shapeValue_eval, shapeValue, baseEntry_real]
  rfl

def shapeJac (d : Ordered) (i : Fin 4) (j : Fin 39) : ℝ :=
  eval₂ (Int.castRingHom ℝ) (values d (nil fiveTarget 0)) (pderiv (colInput j) (shapePoly i))

def shapeMod (a b c : K) (i : Fin 4) (j : Fin 39) : K :=
  eval₂ (Int.castRingHom K) (residueInputs a b c 0) (pderiv (colInput j) (shapePoly i))

theorem shape_entries {k p q : ℝ} {a b c : K}
    (hk : FRed k a) (hp : FRed p b) (hq : FRed q c) (i : Fin 4) (j : Fin 39) :
    FRed (shapeJac (markRecord k p q) i j) (shapeMod a b c i j) :=
  FRed.polynomial _ (inputs_compatible hk hp hq 0)

theorem shape_dual (a b c : K) (i : Fin 4) (j : Fin 39) :
    (shapeValue (seed (residueInputs a b c 0) (colInput j)) i).snd = shapeMod a b c i j := by
  rw [← shapeValue_eval]
  exact (dual_eval _ _ _).2

def tableShape (b c : K) (L R : Fin 39 → ℕ → Dual) (i : Fin 4) (j : Fin 39) : K :=
  let p := tagged b .p (colInput j)
  let q := tagged c .q (colInput j)
  (q * L j (4-i.val) - p * R j (4-i.val) - (q-p) * (baseEntry i : Dual)).snd

theorem tableShape_eq (w : Fin 11 → K) (l r : Fin 13 → K) (a b c t : K)
    (he : residueInputs a b c 0 = lit w l r b c t)
    (L R : Fin 39 → ℕ → Dual)
    (hl : ∀ j n, n < 48 → sideJet false w l b (colInput j) n = L j n)
    (hr : ∀ j n, n < 48 → sideJet true w r c (colInput j) n = R j n)
    (i : Fin 4) (j : Fin 39) : shapeMod a b c i j = tableShape b c L R i j := by
  rw [← shape_dual, he]
  unfold tableShape
  rw [← hl j (4-i.val) (by omega), ← hr j (4-i.val) (by omega)]
  rfl

#print axioms shape_entries
#print axioms tableShape_eq
end
end StructureCompetition.Physical45.Radial.FiveReduction
