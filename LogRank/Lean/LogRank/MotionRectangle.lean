module

public import LogRank.MotionSampling
public import LogRank.LargeBlock

/-! Two public differences yield a genuine constant rectangle for arbitrary orbit-dependent inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

def anchored (f : X → Q × G → Bool) := ∀ x q, f x (q,0) = false

def atLabel (f : X → Q × G → Bool) (z : Q → G) (x : X) (q : Q) := f x (q,z q)

def answers (f : X → Q × G → Bool) (z : Q → G) (a t : G) (s : Bool)
    (x : X) (q : Q) :=
  ((Translates.change (turn a) f x (q,0) ^^ Translates.change (turn t) f x (q,z q)) ^^ s)

omit [Fintype G] in
theorem two_queries (hf : Vertical f c) (z : Q → G) (a t : G) (s : Bool) :
    Computes (answers f z a t s) (c+c) :=
  post (difference ((hf a).pullInputs id (fun q => (q,0)))
    ((hf t).pullInputs id (fun q => (q,z q)))) s

omit [Fintype G] in
theorem correct (hb : anchored f) (z : Q → G) (x : X) (q : Q) (a t : G) (s : Bool)
    (he : (f x (q,a) ^^ f x (q,t+z q)) = s) :
    answers f z a t s x q = atLabel f z x q := by
  simp only [answers,Translates.change,turn,hb x q,add_zero,atLabel,← he]
  exact (show ∀ A B C : Bool, (((false ^^ A) ^^ (B ^^ C)) ^^ (A ^^ C)) = B by decide) _ _ _

theorem Hit.block [Fintype Q] (hG : Spread.Binary G) (hf : Vertical f c)
    (hb : anchored f) (hu : Hit f A T d) (z : Q → G) :
    Block (atLabel f z) A T (d+(c+c+1)) := by
  obtain ⟨R,hr,V,hv,a,t,s,hx,hy,h⟩ := hu.sample hG z
  have he := two_queries hf z a t s
  obtain ⟨P,hp,Q',hq,hh,hj,b,hc⟩ := large_block_of_covers
    (Nat.two_pow_pos _) (he.covers false) (he.covers true) R V
  rw [← two_mul,← pow_succ'] at hh hj
  refine ⟨P,hp.trans hr,Q',hq.trans hv,combine hx hh,combine hy hj,b,?_⟩
  exact fun x i y j => (correct hb z x y a t s (h _ (hp i) _ (hq j))).symm.trans (hc x i y j)

theorem subset_hit [Fintype Q] [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : A.Nonempty) (ht : T.Nonempty) (hf : Vertical f c)
    (hp : 0 < L) (hr : size f A (T ×ˢ univ) < 2^L) :
    Hit f A T (stagesCost L c) := by
  have hw : Bundle (T ×ˢ (univ : Finset G)) T 0 := by
    refine ⟨fun _ h => (mem_product.mp h).1,fun q hq => ?_⟩
    rw [show over (T ×ˢ (univ : Finset G)) q = univ by ext; simp [hq],pow_zero,one_mul,card_univ]
  exact recurse hp (steps L c) le_rfl hG hχ ha ht hw hf hr (iterations hr)
    (by rw [zero_add];exact le_rfl)

end LogRank.Motion
