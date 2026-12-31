import PolarJetFaces

namespace PolarJet

structure Atlas (I V : Type*) [AddCommGroup V] where
  d : V →+ V
  h : I → (V →+ V)
  r : I → (V →+ V)
  cartan : ∀ i x, d (h i x) + h i (d x) = x - r i x
  chain : ∀ i x, d (r i x) = r i (d x)
  after : ∀ i j x, h i (r j x) = 0
  twice : ∀ i j x, r i (r j x) = r j x

variable {I V : Type*} [AddCommGroup V] (E : Atlas I V)

def corr (x : V) : List I → V
  | [] => x
  | i::L => E.h i (corr x L)

def proj (x : V) : List I → V
  | [] => 0
  | i::L => E.r i (corr E x L)

theorem corr_face (x : V) (i : I) (L : List I) :
    faces (corr E x) (i::L) = corr E x L - E.h i (faces (corr E x) L) := by
  rw [faces_prepend]
  simp only [corr]
  rw [faces_map]

theorem proj_face (x : V) (i : I) (L : List I) :
    faces (proj E x) (i::L) = proj E x L - E.r i (faces (corr E x) L) := by
  rw [faces_prepend]
  simp only [proj]
  rw [faces_map]

theorem corr_after_proj (i : I) (x : V) (L : List I) : E.h i (proj E x L) = 0 := by
  cases L with
  | nil => exact map_zero _
  | cons j K => exact E.after i j _

theorem proj_twice (i : I) (x : V) (L : List I) : E.r i (proj E x L) = proj E x L := by
  cases L with
  | nil => exact map_zero _
  | cons j K => exact E.twice i j _

theorem coboundary {x : V} (closed : E.d x = 0) (L : List I) :
    E.d (corr E x L) = faces (corr E x) L - proj E x L := by
  induction L with
  | nil => simp [faces,corr,proj,closed]
  | cons i K ih =>
    rw [corr,proj,corr_face,eq_sub_iff_add_eq.mpr (E.cartan i (corr E x K)),
      ih,map_sub,corr_after_proj]
    abel

theorem closed_chain {x : V} (closed : E.d x = 0) (L : List I) :
    E.d (proj E x L) = -faces (proj E x) L := by
  cases L with
  | nil => simp [proj,faces]
  | cons i K =>
    rw [proj_face,proj,E.chain,coboundary E closed,map_sub,proj_twice]
    abel

theorem double_closed {x : V} (closed : E.d x = 0) (L : List I) :
    E.d (E.d (proj E x L)) = 0 := by
  rw [closed_chain E closed,map_neg,← faces_map]
  simp only [closed_chain E closed]
  have h : faces (fun K => -faces (proj E x) K) L = 0 := by
    simpa only [AddMonoidHom.neg_apply,AddMonoidHom.id_apply,faces_square,neg_zero]
      using faces_map (-(AddMonoidHom.id V)) (faces (proj E x)) L
  rw [h,neg_zero]

end PolarJet
