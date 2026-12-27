import CompensationRoots
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationCert
open StructureCompetition.Physical45.CompensationRoots
structure Three (A : Type) where
 a : A
 b : A
 c : A
 deriving DecidableEq
def embed3 {A : Type} (z a : A) : Three A := ⟨a,z,z⟩
def plus {A : Type} (f : A → A → A) (v w : Three A) : Three A := ⟨f v.a w.a,f v.b w.b,f v.c w.c⟩
def opp {A : Type} (f : A → A) (v : Three A) : Three A := ⟨f v.a,f v.b,f v.c⟩
def prod {A : Type} (add mul : A → A → A) (m v w : Three A) : Three A :=
 let t := mul v.c w.c
 let s := add (add (mul v.b w.c) (mul v.c w.b)) (mul m.c t)
 ⟨add (mul v.a w.a) (mul s m.a),
  add (add (mul v.a w.b) (mul v.b w.a)) (add (mul s m.b) (mul t m.a)),
  add (add (mul v.a w.c) (add (mul v.b w.b) (mul v.c w.a))) (add (mul s m.c) (mul t m.b))⟩
noncomputable def ev {A : Type} (f : A → ℝ) (x : ℝ) (a : Three A) := f a.a + f a.b*x + f a.c*x^2
theorem ev_prod {A : Type} (add mul : A → A → A) (f : A → ℝ)
 (ha : ∀ a b,f (add a b)=f a+f b) (ht : ∀ a b,f (mul a b)=f a*f b)
 (m v w : Three A) (x : ℝ) (hx : x^3=ev f x m) :
 ev f x (prod add mul m v w) = ev f x v * ev f x w := by
 dsimp [ev,prod] at *
 simp only [ha,ht]
 linear_combination -(f v.b*f w.c+f v.c*f w.b+f v.c*f w.c*(x+f m.c))*hx

theorem ev_plus {A : Type} (add : A → A → A) (f : A → ℝ)
 (ha : ∀ a b,f (add a b)=f a+f b) (v w : Three A) (x : ℝ) :
 ev f x (plus add v w)=ev f x v+ev f x w := by
 dsimp [ev,plus];simp only [ha];ring
theorem ev_opp {A : Type} (neg : A → A) (f : A → ℝ)
 (h : ∀ a,f (neg a)= -f a) (v : Three A) (x : ℝ) :
 ev f x (opp neg v)= -ev f x v := by dsimp [ev,opp];simp only [h];ring

abbrev K := Three ℚ
abbrev V := Three K
def redK : K := ⟨-154132926/68474599,-58644168/68474599,-43209863/68474599⟩
def kadd : K → K → K := plus (·+·)
def kmul : K → K → K := prod (·+·) (·*·) redK
def kneg : K → K := opp (-·)
def kq (a : ℚ) : K := ⟨a,0,0⟩
noncomputable def valK (y : ℝ) : K → ℝ := ev Rat.cast y
theorem kadd_sound (y : ℝ) (a b : K) : valK y (kadd a b)=valK y a+valK y b :=
 ev_plus _ _ (fun _ _ => Rat.cast_add ..) _ _ _
theorem kneg_sound (y : ℝ) (a : K) : valK y (kneg a) = -valK y a :=
 ev_opp _ _ (fun _ => Rat.cast_neg ..) _ _
theorem kmul_sound {y : ℝ} (hp : Phi y=0) (a b : K) :
 valK y (kmul a b)=valK y a*valK y b := by
 apply ev_prod _ _ _ (fun _ _ => Rat.cast_add ..) (fun _ _ => Rat.cast_mul ..)
 dsimp [ev,redK]
 norm_num
 unfold Phi at hp
 linear_combination (1/68474599)*hp

noncomputable def valV (y u : ℝ) : V → ℝ := ev (valK y) u
def vadd : V → V → V := plus kadd
def vneg : V → V := opp kneg
def vmul (modV : V) : V → V → V := prod kadd kmul modV
def vk (c : K) : V := ⟨c,kq 0,kq 0⟩
def vq (c : ℚ) : V := vk (kq c)
theorem vadd_sound (y u : ℝ) (a b : V) : valV y u (vadd a b)=valV y u a+valV y u b :=
 ev_plus _ _ (kadd_sound _) _ _ _
theorem vneg_sound (y u : ℝ) (a : V) : valV y u (vneg a) = -valV y u a :=
 ev_opp _ _ (kneg_sound _) _ _
theorem vmul_sound {y u : ℝ} (hp : Phi y=0) (m : V) (hu : u^3=valV y u m) (a b : V) :
 valV y u (vmul m a b)=valV y u a*valV y u b :=
 ev_prod _ _ _ (kadd_sound _) (kmul_sound hp) _ _ _ _ hu
theorem vk_sound (y u : ℝ) (a : K) : valV y u (vk a)=valK y a := by
 simp [valV,ev,vk,valK,kq]
theorem vq_sound (y u : ℝ) (a : ℚ) : valV y u (vq a)=(a : ℝ) := by
 simp [valV,ev,vq,vk,valK,kq]
#print axioms vmul_sound
end StructureCompetition.Physical45.CompensationCert
