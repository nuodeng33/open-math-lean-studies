import KSFinalGJets

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

namespace Shape
variable (s : Shape m r)


theorem same_end (i j k : Axis m r) (hij : i≠j) (hkj : k≠j) :
    br (s.rot i j) (s.rot k j) = -(s.w j • s.rot i k) := by
  rw [s.rot_flip i j,s.rot_flip k j,br_neg_left,br_neg_right,neg_neg,
    s.same_start _ _ _ hij.symm hkj.symm]

theorem chain (i j k : Axis m r) (hij : i≠j) (hjk : j≠k) :
    br (s.rot i j) (s.rot j k) = s.w j • s.rot i k := by
  rw [s.rot_flip i j,br_neg_left,s.same_start _ _ _ hij.symm hjk,neg_neg]

def P := s.rot a b
def X (i : Fin m) := s.rot (c i) b
def Y (j : Fin r) := s.rot a (e j)
def Z (i : Fin m) (j : Fin r) := s.rot (c i) (e j)

theorem xp (i : Fin m) : br (s.X i) s.P = s.rot a (c i) := by
  rw [X,P,s.same_end _ _ _ (by simp [c,b]) (by simp [a,b]),w_b,one_smul,
      s.rot_flip (c i) a,neg_neg]

theorem yp (j : Fin r) : br (s.Y j) s.P = s.rot b (e j) := by
  rw [Y,P,s.same_start _ _ _ (by simp [a,e]) (by simp [a,b]),w_a,one_smul,
      s.rot_flip (e j) b,neg_neg]

theorem xxp (i : Fin m) :
    br (s.X i) (br (s.X i) s.P) = s.p i • s.P := by
  rw [s.xp,X,P,br_swap,s.chain _ _ _ (by simp [a,c]) (by simp [c,b]),w_c,
    neg_smul,neg_neg]

theorem xyp (i : Fin m) (j : Fin r) :
    br (s.X i) (br (s.Y j) s.P) = s.Z i j := by
  rw [s.yp,X,Z,s.chain _ _ _ (by simp [c,b]) (by simp [b,e]),w_b,one_smul]

theorem yxp (i : Fin m) (j : Fin r) :
    br (s.Y j) (br (s.X i) s.P) = s.Z i j := by
  rw [s.xp,Y,Z,s.same_start _ _ _ (by simp [a,e]) (by simp [a,c]),w_a,one_smul,
    s.rot_flip (e j) (c i),neg_neg]

theorem xz (i : Fin m) (j : Fin r) :
    br (s.X i) (s.Z i j) = -(s.p i • s.rot (e j) b) := by
  rw [X,Z,s.same_start _ _ _ (by simp [c,b]) (by simp [c,e]),w_c,neg_smul,
    neg_neg,s.rot_flip b (e j),smul_neg]

end Shape

end Standard
end
end KSFinal
