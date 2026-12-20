module
public import FastSelection
public import GaussianFreeze
public import ClassifiedVerdict
public import SingleVerdict
public import PureTail
@[expose] public section

/-! Finite decisions in the coin-line ReLU model (Xu, v1): kernel entry points.
This module only imports checked files and prints the dependency surface.
No #eval, search, unverified certificate input or new assumptions. -/
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Mixed.Geometry

#print axioms finite_laws
#print axioms finite_no_ties
#print axioms theorem_one
#print axioms strict_finite_test
#print axioms selection_limit
#print axioms proposition_two
#print axioms Cert.certify_sound
#print axioms Cert.certify_eventual
#print axioms Cert.compute_spec
#print axioms Cert.computeFast_spec
#print axioms Cert.target_zero
#print axioms Tracks.propagates
#print axioms Tracks.probe_noninc
#print axioms Geometry.pure_persistent
#print axioms Geometry.pure_finite
#print axioms Basin.finite_freezing
#print axioms gaussian_freezing
#print axioms probe_error
#print axioms ratio_law
#print axioms classified_width_two
#print axioms Ray.four_exact
#print axioms generic_single_live
#print axioms gaussian_single_live
