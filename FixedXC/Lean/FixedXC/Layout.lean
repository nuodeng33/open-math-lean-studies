module

public import FixedXC.Region

/-! A recursive choice fixes a set of allowed rows. Its main coefficients
depend only on the terminal index. The auxiliary dictionary is independent
of the test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {X S G : Type} {k b r : ℕ}

structure Layout (X S : Type) (k : ℕ) where
  tag : X → Fin k
  inside : S → X → Prop

def Partition (L : Layout X S k) (sel : X → S) : Prop :=
  ∀ x y, L.inside (sel x) y ↔ sel y = sel x

structure Tile (X : Type) (b : ℕ) where
  weight : X → ℝ
  pos : ∀ x, 0 < weight x
  aux : Dictionary X (Fin b)

def Tile.serves (T : Tile X b) (tag : X → Fin k) (R : X → Prop) (f : X → ℝ) : Prop :=
  ∃ a : Fin k → ℝ, (∀ l, 0 ≤ a l) ∧ On T.aux R (fun x => f x - T.weight x * a (tag x))

def Plan (L : Layout X S k) (b : ℕ) (P : X → Row r) : Prop :=
  ∃ D : S → Tile X b, ∀ c : Row r, (∀ x, 0 ≤ eval (P x) c) →
    ∃ sel : X → S, Partition L sel ∧
      ∀ x, (D (sel x)).serves L.tag (L.inside (sel x)) (fun i => eval (P i) c)

def Tile.primary (T : Tile X b) (tag : X → Fin k) : Dictionary X (Fin k) where
  row x i := if i = tag x then T.weight x else 0
  nn x _ := by split; exact (T.pos x).le; exact le_rfl

lemma Tile.serves.rep {T : Tile X b} {tag : X → Fin k} {R : X → Prop} {f : X → ℝ}
    (h : T.serves tag R f) : On ((T.primary tag).join T.aux) R f := by
  obtain ⟨a,ha,hr⟩ := h
  have hp : On (T.primary tag) R (fun x => T.weight x * a (tag x)) := by
    refine ⟨a,ha,fun x _ => ?_⟩
    simp [Tile.primary,ite_mul]
  exact (hp.add hr).congr (fun x _ => by ring)

theorem Plan.width [Fintype X] [Fintype S] {L : Layout X S k} {P : X → Row r}
    (h : Plan L b P) {J : Type} (M : X → J → ℝ)
    (hm : ∀ i j, 0 ≤ M i j) (hp : ∀ j, ∃ c, ∀ i, M i j = eval (P i) c) :
    PolygonXC.Width M (Fintype.card S * (k+b)) := by
  classical
  obtain ⟨D,hD⟩ := h
  let V (s : S) := padded (((D s).primary L.tag).join (D s).aux) (L.inside s) id
  refine (family V).width (by simp) (fun j => ?_)
  obtain ⟨c,hc⟩ := hp j
  obtain ⟨sel,hs,hr⟩ := hD c (fun i => (hm i j).trans_eq (hc i))
  let U := Finset.univ.image sel
  let F (s) (i) := if L.inside s i then M i j else 0
  have hf (s) (h : s ∈ U) : (family V).Represents (F s) := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    apply represents_family V (sel x)
    exact ((hr x).rep.congr (g := fun i => M i j) (fun i _ => hc i)).small
  have he (i) : ∑ s ∈ U, F s i = M i j := by
    rw [Finset.sum_eq_single_of_mem (sel i) (Finset.mem_image_of_mem sel (Finset.mem_univ i))]
    · exact ite_eq_left ((hs i i).mpr rfl)
    intro s h hne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ite_eq_right (fun h => hne ((hs x i).mp h).symm)
  simpa only [he] using represents_sum (family V) U F hf

def Tile.empty (X : Type) (b : ℕ) : Tile X b :=
  ⟨fun _ => 1,fun _ => one_pos,blank _ _⟩

def initial (k : ℕ) : Layout (Fin k) Unit k := ⟨id,fun _ _ => True⟩

theorem initial_plan (P : Fin k → Row r) (b : ℕ) : Plan (initial k) b P := by
  refine ⟨fun _ => Tile.empty _ _,fun c hc => ⟨fun _ => (), fun _ _ => iff_of_true trivial rfl,?_⟩⟩
  exact fun _ => ⟨_,hc,On.zero _ (fun x _ => by simp [Tile.empty,initial])⟩

end FixedXC.Power
