"""Replay the four source reports and the synthesis arithmetic with standard Python."""

import hashlib
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "inputs/contact/verify_contact.py",
    "inputs/contact/weighted_fibres.py",
    "inputs/six/verify.py",
    "inputs/five-d/verify.py",
    "inputs/five-c/verify.py",
    "../cubic/verify.py",
    "contact_shapes.py",
    "cyclic_contact.py",
    "five_bridge.py",
    "four_real_branches.py",
    "schubert_direction.py",
    "schubert_vertical.py",
    "bc_common.py",
    "tail_signs.py",
    "cofactor_monodromy.py",
    "root_pencil_curve.py",
    "five_next.py",
    "vertical_next.py",
    "a_prefix_inverse.py",
    "a_quartic_wall.py",
    "c_wall_duals.py",
    "c_norm_filter.py",
    "repeated_root_pencil.py",
    "two_support.py",
    "sparse_directions.py",
    "vertical_third.py",
    "five_third.py",
    "five_residue_rur.py",
    "h_zero.py",
    "d1_chart.py",
    "d1_simple_fiber.py",
    "rur_support_data.py",
    "vertical_endpoint.py",
    "prefix_condition.py",
    "equivariant_b11.py",
    "weighted_b_direction.py",
    "five_mark_horizontal.py",
    "q_last_angle.py",
    "flag_chow.py",
    "strong_slot_support.py",
    "head_surface.py",
    "outer_packet_moments.py",
    "moving_sextic_sheets.py",
    "real_oval_signs.py",
    "upper_product_pole.py",
    "even_axis_divisor.py",
    "fixed_flag_norm.py",
    "even_axis_angular.py",
)

ALGEBRA_SCRIPTS = (
    "five_residue_degree.py",
    "residue_upper.py",
    "q_cubic_boundary.py",
    "q_pole_deep.py",
    "d1_horizontal_upper.py",
    "d1_horizontal_boundary.py",
    "d1_native_rur.py",
    "d1_endpoints.py",
    "d1_finite_poles.py",
    "d1_collision_poles.py",
    "d1_ray_poles.py",
    "d1_cone_poles.py",
    "d1_ordinary_exhaustion.py",
    "d1_bzero.py",
    "d1_nzero.py",
    "d1_nzero_jets.py",
    "pole_permutations.py",
    "d1_frobenius.py",
    "high_head_shapes.py",
    "balanced_head.py",
    "odd_head_cubic.py",
    "balanced_head_conic.py",
    "balanced_pade_axes.py",
    "balanced_pade_boundary.py",
    "subdominant_quintic.py",
    "first_gap_conics.py",
    "dominant_quintic.py",
    "quintic_finite_angle.py",
    "quintic_pole_angle.py",
    "quartic_scale_jet.py",
    "quartic_scale_boundary.py",
    "sextic_resonance.py",
    "weak_quintic_angles.py",
    "resonant_linear_slot.py",
    "strong_linear_slot.py",
    "critical_linear_slot.py",
    "resonant_finite_slot.py",
    "balanced_pade_high_curve.py",
    "quartic_scale_image.py",
    "quartic_scale_last.py",
    "quartic_sextic_radius.py",
    "quartic_sextic_obstruction.py",
    "quartic_weak_gap.py",
    "quartic_weak_axes.py",
    "quartic_nonic_lift.py",
    "even_axis_height.py",
    "even_axis_first.py",
    "even_axis_native.py",
    "even_axis_constant_column.py",
    "even_axis_exceptional.py",
    "even_axis_horizontal_genus.py",
    "even_axis_quadric_poles.py",
    "even_axis_quadric_section.py",
    "even_axis_real_cert.py",
    "even_axis_mixed.py",
    "even_axis_degree_bound.py",
    "even_axis_face_basis.py",
    "even_axis_binary_translation.py",
    "even_axis_binary_lift.py",
    "even_axis_weight_sixteen.py",
    "even_axis_small_faces.py",
    "even_axis_binary_32.py",
    "even_axis_binary_neighbours.py",
    "even_axis_weight_64.py",
    "even_axis_tropical_components.py",
    "even_axis_tropical_carriers.py",
    "even_axis_binary_annulus.py",
    "even_axis_null_fifteen.py",
    "superquartic_balanced.py",
    "balanced_unit_reduction.py",
    "balanced_binomial_moments.py",
    "balanced_octic_finite.py",
    "balanced_unit_double_axis.py",
    "quartic_singular_balanced.py",
    "quartic_singular_deep.py",
    "quartic_singular_half.py",
    "quartic_singular_thirteen.py",
    "nonunit_thirteen_degree.py",
    "thirteen_monodromy.py",
    "quartic_special_fourteen.py",
    "half_special_shifts.py",
    "quartic_half_second.py",
    "quartic_singular_opposite.py",
    "quartic_linear_head_weighted.py",
    "quartic_linear_head_last.py",
    "even_axis_pencil.py",
    "outer_quartet_face.py",
    "balanced_pade_terminal.py",
    "quartic_linear_head_zero.py",
    "quartic_zero_quintic.py",
    "quartic_crossing_core.py",
    "quartic_crossing_tangent.py",
    "real_nonic_contact.py",
    "real_double_contact_line.py",
    "balanced_pade_angle_index.py",
    "balanced_pade_signed_angle.py",
    "balanced_pade_tail_axes.py",
    "dominant_octic_head.py",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--with-algebra",action="store_true",
                        help="also use python-flint, SymPy, NumPy and SciPy for the boundary certificates")
    args=parser.parse_args()
    inputs = ROOT / "inputs"
    for row in (inputs / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        if hashlib.sha256((inputs / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Input hash mismatch for {name}")
    print("All source hashes match.", flush=True)
    scripts=SCRIPTS+ALGEBRA_SCRIPTS if args.with_algebra else SCRIPTS
    for name in scripts:
        print(name, flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / name)], cwd=ROOT, check=True)
    print(f"Passed all {len(scripts)} exact checks.")


if __name__ == "__main__":
    main()
