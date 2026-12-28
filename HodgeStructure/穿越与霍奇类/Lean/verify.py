"""Recompile the proof modules and audit in a private build directory.

Usage (Lean 4.37.1 and Python 3.10+):
    python -B verify.py --packages PATH_TO_PREBUILT_DOT_LAKE_PACKAGES
or, from this directory after 'lake update' and 'lake exe cache get':
    python -B verify.py

No dependency downloads, project edits, or binary proof files are needed
from the study bundle. Only the preinstalled dependencies are loaded.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
MODULES = ("SignedLoop", "WindingCost", "SamplesGraph", "PeriodTest", "ProjectionCount", "CentralBlocks", "SexticPencil", "PencilTransport", "PicardLifts", "BlockPenalty", "Fusion", "MenuBounds", "Passage", "ExactCube", "Cubical", "Relaxed", "ParitySupport", "RootPassage", "BudgetTable", "ConeTest", "DoublePlane", "PlaneLoop", "PlaneUpper", "PlaneAnswer", "SignEnergy", "FourBlocks", "OddBudget", "SignInput", "MomentTest", "BlockLift", "Audit")
TARGETS = "SignedLoop.detect_not_hidden SignedLoop.balanced_exact SignedLoop.full_detection_iff SignedLoop.signed_witness SignedLoop.one_loop_iff SignedLoop.missing_slot SignedLoop.line_test SignedLoop.reciprocal_test SignedLoop.no_common_reader SignedLoop.visible_integer SignedLoop.positive_blind SignedLoop.detect_iff_visible SignedLoop.support_test SignedLoop.one_sided_invisible SignedLoop.cost_cons SignedLoop.rec_cons SignedLoop.full_cons SignedLoop.cost_ge_length SignedLoop.odd_lower SignedLoop.even_cost SignedLoop.odd_cost SignedLoop.forty_one SignedLoop.list_detect SignedLoop.detected_costs SignedLoop.forty_one_detected Samples.neuron Samples.neuron_opp Samples.coord_add Samples.plus_test Samples.minus_test Samples.axis_iff Samples.real_axis Samples.pair_sample Samples.pair_iff Samples.graph_test SpecialForm.period_identity SpecialForm.period_iff SpecialForm.relative_square SpecialForm.surface_period ProjectionCount.extend_exact ProjectionCount.projections ProjectionCount.triangle_bound ProjectionCount.price_bound ProjectionCount.price_realized ProjectionCount.double_price_bound ProjectionCount.two_slot_price CentralBlocks.closed CentralBlocks.cut_step CentralBlocks.same_block CentralBlocks.unique_step CentralBlocks.middle CentralBlocks.rank_log_bound CentralBlocks.restore SexticPencil.complete_square SexticPencil.scale_gamma SexticPencil.critical_points SexticPencil.parameters SexticPencil.hessian SexticPencil.boundary SexticPencil.infinity_gradient SexticPencil.relation PencilTransport.word_formula PencilTransport.word_mod_square PencilTransport.lengths PencilTransport.neighbors PencilTransport.killed_by_two PencilTransport.lifts PicardLifts.residual PicardLifts.mod_nine PicardLifts.fifth PicardLifts.vanishing PicardLifts.order_nine PicardLifts.no_lift PicardLifts.layers PicardLifts.prime_twenty_three BlockPenalty.column_bound BlockPenalty.capacity_bound Fusion.barrier Fusion.at_barrier Fusion.radial Fusion.crossing Fusion.meets_axis Fusion.forced_at_optimum Fusion.minimum Fusion.variation Fusion.fixed_move Fusion.handle_move Fusion.displacement Fusion.count_points Fusion.sphere_three Fusion.trefoil Fusion.merge_two MenuBounds.clip MenuBounds.clip_unique MenuBounds.equality_forces_uniform MenuBounds.fill MenuBounds.delay_coordinate MenuBounds.threshold MenuBounds.sharp_floor MenuBounds.odd_residue MenuBounds.exclude_first MenuBounds.simultaneous MenuBounds.odd_neighbors MenuBounds.two_profiles MenuBounds.optimal_profiles MenuBounds.face_index MenuBounds.integer_capacity Passage.same_log Passage.log_end Passage.must_meet_zero Passage.neg_interval Passage.reflection Passage.critical Passage.bounds Passage.positive_axis Passage.axis Passage.monotone_term Passage.semicircle_cost Passage.end_lo Passage.end_hi Passage.ordered Passage.extreme Passage.middle Passage.tilt_range Passage.tilt_zero Passage.tilt_one Passage.endpoints Passage.arc_cost Passage.high_arc Passage.low_arc Passage.any_slice Passage.lower_slice Passage.two_suffice Passage.best_of_two Passage.switch_point Passage.uniform_lower Passage.uniform_minimum Passage.additive_error Passage.no_continuous_winner Passage.change_bound Passage.change_at_zero Passage.change_at_one Passage.budget_pair ExactCube.cone_continuous ExactCube.line_continuous ExactCube.line_cone ExactCube.line_left ExactCube.line_right ExactCube.same_origin ExactCube.forced_up ExactCube.forced_down ExactCube.through_origin ExactCube.opposite ExactCube.closed_hits ExactCube.closed_cost ExactCube.separate ExactCube.exponential ExactCube.covers ExactCube.exact_size Cubical.here Cubical.away Cubical.no_step Cubical.twice Cubical.commute Cubical.dd Cubical.closed Cubical.extend Cubical.flat Cubical.total_shift Cubical.total_sub Cubical.total_sum Cubical.telescope Cubical.total_on_slice Cubical.total_null Cubical.one Cubical.some_nonzero Cubical.grid Cubical.small Cubical.first Cubical.last Cubical.miranda Relaxed.request Relaxed.bad Relaxed.continuous_entry Relaxed.simultaneous Relaxed.need_more Relaxed.too_few Relaxed.core Relaxed.rad_limits Relaxed.common_price Relaxed.interpolation Relaxed.positive_width Relaxed.left_pos Relaxed.right_bound Relaxed.separate Relaxed.clear Relaxed.off_window Relaxed.safe Relaxed.works Relaxed.exact_relaxed Relaxed.one_policy Relaxed.below ParitySupport.local_bound ParitySupport.merge ParitySupport.cover_cost ParitySupport.half_remains ParitySupport.even_card ParitySupport.recover ParitySupport.has_member ParitySupport.is_trial ParitySupport.trial_card ParitySupport.count ParitySupport.twenty_one RootPassage.Stable.comp RootPassage.singleton_stable RootPassage.roots_stable RootPassage.roots_card RootPassage.label_locally RootPassage.label_constant RootPassage.good_slit RootPassage.corrected_pow RootPassage.corrected_cont RootPassage.occupied_constant RootPassage.orbit_bound RootPassage.loop_bound RootPassage.retain RootPassage.same_slices RootPassage.flat_one RootPassage.turn_upper RootPassage.circle_orbit RootPassage.turn_exact RootPassage.stable_iff_hausdorff RootPassage.loop_then_retain RootPassage.fits_iff RootPassage.four_coordinates BudgetTable.cost_le BudgetTable.antitone BudgetTable.necessary BudgetTable.corner_mem BudgetTable.realize BudgetTable.minimum ConeTest.turn_rule ConeTest.flat_rule ConeTest.scale_cost ConeTest.keeps ConeTest.shrink_continuous ConeTest.contractible ConeTest.same_total_different_choices ConeTest.stable_transport ConeTest.radial_price ConeTest.serves_iff ConeTest.sweep_bound ConeTest.five_contractible DoublePlane.at_pole DoublePlane.cont_X DoublePlane.cont_Y DoublePlane.cont_P DoublePlane.rotates_P DoublePlane.price_range DoublePlane.price_zero DoublePlane.price_one DoublePlane.lower DoublePlane.bound DoublePlane.shorten_norm DoublePlane.shorten_price DoublePlane.target_cont DoublePlane.target_rotate DoublePlane.full_choice DoublePlane.pick_pow DoublePlane.pick_cont DoublePlane.pick_rotate DoublePlane.one_choice DoublePlane.exact_cost DoublePlane.carry DoublePlane.reset DoublePlane.at_saddle DoublePlane.at_merge SignEnergy.toggle_twice SignEnergy.toggle_value SignEnergy.square_one SignEnergy.orthogonal SignEnergy.parseval SignEnergy.support_ball SignEnergy.energy SignEnergy.flipCell_twice SignEnergy.mem_parities SignEnergy.flip_parity SignEnergy.flip_bucket SignEnergy.bucket_size SignEnergy.row_total SignEnergy.even_size SignEnergy.two_count SignEnergy.weighted_shift SignEnergy.base_count SignEnergy.empty_par SignEnergy.erase_par SignEnergy.count_charge SignEnergy.excess_nil SignEnergy.excessV_nil SignEnergy.excess_ge SignEnergy.excessV_ge SignEnergy.shift_bound SignEnergy.pair_budget SignEnergy.some_pair SignEnergy.mass_bound SignEnergy.bound_sq SignEnergy.odd_budget SignEnergy.degree_two SignEnergy.permute_slot SignEnergy.exchange_formula SignEnergy.separate_injective SignEnergy.pair_formula SignEnergy.from_local CenterCheck.majorant CenterCheck.six_moments CenterCheck.excludes_five CenterCheck.balance BlockLift.listed BlockLift.binary BlockLift.prices BlockLift.block_test BlockLift.fee_linear BlockLift.score_linear BlockLift.score_smul BlockLift.score_add BlockLift.score_zero BlockLift.score_prepend BlockLift.scores BlockLift.dual BlockLift.lower BlockLift.step_good BlockLift.step_extra BlockLift.realized BlockLift.minimum BlockLift.positive_multiple BlockLift.all_slices BlockLift.first_price BlockLift.ordinary_total BlockLift.pair_iff BlockLift.fifth_price".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages")
    cli.add_argument("--fresh", action="store_true",
                     help="in addition, replay all imports of Audit in a fresh kernel environment")
    cli.add_argument("--skip-replay", action="store_true",
                     help="skip leanchecker only, for systems without this executable")
    args = cli.parse_args()
    require(not (args.skip_replay and args.fresh), "Conflicting options")
    pkg = args.packages.resolve(strict=True)
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    rev = subprocess.check_output(["git", "-C", str(pkg/"mathlib"), "rev-parse", "HEAD"],
                                  text=True).strip()
    require(rev == REV, "Wrong mathlib revision: " + rev)
    print("mathlib", rev, flush=True)
    libs = [p/".lake"/"build"/"lib"/"lean" for p in sorted(pkg.iterdir())
            if (p/".lake"/"build"/"lib"/"lean").is_dir()]
    require((pkg/"mathlib"/".lake"/"build"/"lib"/"lean") in libs, "No mathlib oleans")
    with tempfile.TemporaryDirectory(prefix="winding_") as temp:
        dest = Path(temp)
        env = os.environ.copy()
        env.update(LEAN_PATH=os.pathsep.join(map(str, [dest]+libs)), LEAN_NUM_THREADS="1")
        # Use the same compiler inside and outside the ephemeral directory.
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT,
                                            text=True).strip())
        def run(command):
            exe = shutil.which(command[0], path=str(prefix/"bin"))
            require(exe, "Missing " + command[0])
            print("$", " ".join(command), flush=True)
            p = subprocess.run([exe, *command[1:]], cwd=dest, env=env, text=True,
                               encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end="", flush=True)
            require(p.returncode == 0, "Nonzero exit code " + str(p.returncode))
            return p.stdout

        for name in MODULES:
            src = ROOT/(name+".lean")
            code = src.read_bytes()
            require(not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|sorryAx)\b",
                                  code), "Forbidden source token in " + name)
            print(name, hashlib.sha256(code).hexdigest(), flush=True)
            (dest/src.name).write_bytes(code)
            text = run(["lean", "-j1", "--trust=0", "-DwarningAsError=true",
                        "-o", name+".olean", name+".lean"])
            if name == "Audit":
                seen = {}
                reports = re.findall(
                    r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
                    text, flags=re.MULTILINE)
                for thm, body in reports:
                    require(thm not in seen, "Duplicate axiom report for " + thm)
                    axioms = {x.strip() for x in body.split(",") if x.strip()}
                    require(axioms <= AXIOMS, "Unexpected axiom for " + thm)
                    seen[thm] = axioms
                require(len(seen) == len(TARGETS) and set(seen) == set(TARGETS),
                        "Audit mismatch. Missing or unexpected targets: " +
                        ", ".join(sorted(set(seen) ^ set(TARGETS))))
                print("Axiom audit PASS:", len(seen), "declarations", flush=True)
        if not args.skip_replay:
            for name in MODULES[:-1]:
                run(["leanchecker", "--verbose", name])
            if args.fresh:
                run(["leanchecker", "--verbose", "--fresh", "Audit"])
            print("Kernel replay PASS", flush=True)
    print("Clean build PASS")


if __name__ == "__main__":
    main()
