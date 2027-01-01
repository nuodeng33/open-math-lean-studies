import FixedCurveAdjoint

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (L : Pairing T)

theorem adj_eta (x : A) (y : S) : L.dbl (eta D x) y = L.src x (traceEta D y) := by
  simp only [eta,traceEta,LinearMap.sub_apply,map_sub,L.diag,L.first,L.second]

theorem adj_line (y : S) (z : V) : L.mid (line G y) z = L.dbl y (unline G z) := by
  simp only [line,unline,LinearMap.sub_apply,map_sub,L.line_a,L.line_b]

theorem adj_cover (z : V) (q : Q) :
    L.tgt (toBase T z) q = (2 : ℚ)⁻¹ • L.mid z (fromBase T q) := by
  simp only [toBase,fromBase,LinearMap.comp_apply,LinearMap.smul_apply,
    map_smul,L.finite,L.blow]

theorem adj_pair (x : A) (q : Q) :
    L.tgt (send T x) q = (4 : ℚ) • (L.src x (recover T q)) := by
  simp only [recover,send,read,LinearMap.comp_apply,LinearMap.smul_apply,
    adj_cover,adj_line,adj_eta,map_smul]
  module

end FixedCurve
