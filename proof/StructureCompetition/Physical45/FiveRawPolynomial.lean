module
public import StructureCompetition.Physical45.FiveDerivativeBridge
public import Mathlib.Algebra.MvPolynomial.PDeriv
@[expose] public section
namespace StructureCompetition.Physical45.Radial.RawPolynomial
open Marks45 Transition45 MvPolynomial
noncomputable section
variable {A : Type*} [CommRing A]
def growH (w : Fin 11 → A) (i : ℕ) : A :=
  (1)*(if i = 2 then 1 else 0) + (w 0)*(if i = 13 then 1 else 0) +
    (w 3)*(if i = 25 then 1 else 0) + (w 6)*(if i = 36 then 1 else 0)

def growT (w : Fin 11 → A) (i : ℕ) : A :=
  (1)*(if i = 3 then 1 else 0) + (w 1)*(if i = 14 then 1 else 0) +
    (w 2)*(if i = 13 then 1 else 0) + (w 4)*(if i = 26 then 1 else 0) +
    (w 5)*(if i = 25 then 1 else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if i = 37 then 1 else 0) +
    (w 7)*(if i = 36 then 1 else 0)

def growN (w : Fin 11 → A) (d : Fin 13 → A) (i : ℕ) : A :=
  (1)*(if i = 2 then 1 else 0) + (w 0)*(if i = 13 then 1 else 0) +
    (w 3)*(if i = 25 then 1 else 0) + (w 6)*(if i = 36 then 1 else 0) +
    (d 1)*(if i = 1 then 1 else 0) + (d 3)*(if i = 12 then 1 else 0) +
    (d 5)*(if i = 24 then 1 else 0)

def growM (half : A) (w : Fin 11 → A) (d : Fin 13 → A) (i : ℕ) : A :=
  (1)*(if i = 3 then 1 else 0) + (w 1)*(if i = 14 then 1 else 0) +
    (w 2)*(if i = 13 then 1 else 0) + (w 4)*(if i = 26 then 1 else 0) +
    (w 5)*(if i = 25 then 1 else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if i = 37 then 1 else 0) +
    (w 7)*(if i = 36 then 1 else 0) + (half*d 2)*(if i = 1 then 1 else 0) +
    (half*d 4)*(if i = 12 then 1 else 0) + (half*d 6)*(if i = 24 then 1 else 0)

def gmulN (w : Fin 11 → A) (d : Fin 13 → A) (p : ℕ → A) (i : ℕ) : A :=
  (1)*(if 2 ≤ i then p (i-2) else 0) + (w 0)*(if 13 ≤ i then p (i-13) else 0) +
    (w 3)*(if 25 ≤ i then p (i-25) else 0) + (w 6)*(if 36 ≤ i then p (i-36) else 0) +
    (d 1)*(if 1 ≤ i then p (i-1) else 0) + (d 3)*(if 12 ≤ i then p (i-12) else 0) +
    (d 5)*(if 24 ≤ i then p (i-24) else 0)

def gmulM (half : A) (w : Fin 11 → A) (d : Fin 13 → A) (p : ℕ → A) (i : ℕ) : A :=
  (1)*(if 3 ≤ i then p (i-3) else 0) + (w 1)*(if 14 ≤ i then p (i-14) else 0) +
    (w 2)*(if 13 ≤ i then p (i-13) else 0) + (w 4)*(if 26 ≤ i then p (i-26) else 0) +
    (w 5)*(if 25 ≤ i then p (i-25) else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if 37 ≤ i then p (i-37) else 0) +
    (w 7)*(if 36 ≤ i then p (i-36) else 0) + (half*d 2)*(if 1 ≤ i then p (i-1) else 0) +
    (half*d 4)*(if 12 ≤ i then p (i-12) else 0) + (half*d 6)*(if 24 ≤ i then p (i-24) else 0)

def gside (w : Fin 11 → A) (d : Fin 13 → A) (i : ℕ) : A :=
  d 7 * growT w i + d 8 * growH w i + d 9 * (if i = 1 then 1 else 0) +
    (if i = 0 then d 10 else 0) + d 11 * (if i = 12 then 1 else 0) +
    d 12 * (if i = 24 then 1 else 0)

def garm (half : A) (w : Fin 11 → A) (d : Fin 13 → A) (v : A) (n : ℕ) : A :=
  d 0 * gmulN w d (growN w d) n + gmulN w d (growM half w d) n +
    v * gmulM half w d (growM half w d) n + gside w d n
def tr (b : ℕ) (f : ℕ → A) (n : ℕ) : A := if degreeAt n ≤ b then f n else 0
def con (f g : ℕ → A) (n : ℕ) : A :=
 ∑ i ∈ Finset.range (n+1), tr 24 f i * tr 20 g (n-i)
def main (w : Fin 11 → A) (l r : Fin 13 → A) (p q half target : A) (i : ℕ) : A :=
 let L n := q*garm half w l p n - p*garm half w r q n
 let U n := garm half w r q n-garm half w l p n-w 8*L n
 con U L i + (q-p)^2*(w 9*growT w i+w 10*growH w i-target)

theorem real_eq (w : Cubic) (d : Ordered) (a : Fin 39) :
 main d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (1/2:ℝ) (nil w a) (address (slot a)) =
 clearedRows w d a := by rfl

inductive Input where
 | shared (i : Fin 11)
 | left (i : Fin 13)
 | right (i : Fin 13)
 | p | q | half | target
 deriving DecidableEq
def values (d : Ordered) (T : ℝ) : Input → ℝ
 | .shared i => d.1 i
 | .left i => d.2.1 i
 | .right i => d.2.2.1 i
 | .p => d.2.2.2.1
 | .q => d.2.2.2.2
 | .half => 1/2
 | .target => T

abbrev Poly := MvPolynomial Input ℤ
def rowPoly (i : ℕ) : Poly :=
 main (fun j => X (.shared j)) (fun j => X (.left j)) (fun j => X (.right j))
   (X .p) (X .q) (X .half) (X .target) i

section Mapping
variable {B : Type*} [CommRing B] (f : A →+* B)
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
theorem map_main (w : Fin 11 → A) (l r : Fin 13 → A) (p q h t : A) (i : ℕ) :
 f (main w l r p q h t i)=main (f ∘ w) (f ∘ l) (f ∘ r) (f p) (f q) (f h) (f t) i := by
 simp [main,con,tr,apply_ite f,mapArm,mapH,mapT]
end Mapping

theorem row_eval (w : Cubic) (d : Ordered) (a : Fin 39) :
 eval₂ (Int.castRingHom ℝ) (values d (nil w a)) (rowPoly (address (slot a))) = clearedRows w d a := by
 let f := eval₂Hom (Int.castRingHom ℝ) (values d (nil w a))
 change f (main _ _ _ _ _ _ _ _) = _
 rw [map_main]
 simpa [f,Function.comp_def,values] using real_eq w d a

#print axioms row_eval
end
end StructureCompetition.Physical45.Radial.RawPolynomial
