import Statements

/-! Audit the transitive dependencies of each endpoint independently. -/
open Lean
run_cmd do
  let env ← getEnv
  let targets : List (Name × List Name) := [
    (``RateCut.broadcast_iff, [``RateCut.Broadcast.possible, ``RateCut.Possible.broadcast, ``RateCut.Store.cover]),
    (``RateCut.contract, [``RateCut.Limit.contract, ``RateCut.Limit.restrict, ``RateCut.Possible.limit, ``RateCut.thinAll, ``RateCut.regularize]),
    (``RateCut.Clones.equiv, [``RateCut.Clones.up, ``RateCut.Clones.down, ``RateCut.Clones.mask_large, ``RateCut.tables, ``RateCut.contract]),
    (``RateCut.Clones.frame, [``RateCut.validAt]),
    (``RateCut.Half.down, [``RateCut.half_bound, ``RateCut.Half.hide_cap, ``RateCut.Half.payload, ``RateCut.contract]),
    (``RateCut.Half.lift, [``RateCut.Half.chart, ``RateCut.Half.Chart.send_valid, ``RateCut.Half.Chart.test_decode, ``RateCut.Half.Chart.sim_decode, ``RateCut.Half.Chart.separate_decode]),
    (``RateCut.Board.sixToThree_iff, [``RateCut.Board.doubleAt_iff, ``RateCut.Board.unicast_iff, ``RateCut.Half.down, ``RateCut.Half.lift]),
    (``RateCut.Board.integer_iff, [``RateCut.Board.core_iff, ``RateCut.Board.repeat_iff, ``RateCut.Board.reduce_iff, ``RateCut.Board.pad_iff, ``RateCut.Half.down, ``RateCut.Half.lift, ``RateCut.Clones.equiv]),
    (``RateCut.Board.integer_low, [``RateCut.Board.unicast_low]),
    (``Threshold.aligned_iff, [``Threshold.paint_of_rank, ``Threshold.paint_valid, ``RateCut.Possible.limit]),
    (``Threshold.below_iff, [``RateCut.Possible.limit, ``RateCut.Box.Meets.one]),
    (``RateCut.Fraction.penny, [``RateCut.Fraction.refineCap, ``RateCut.Fraction.Cap.join, ``RateCut.Fraction.Cap.join_low, ``RateCut.Fraction.path, ``RateCut.Fraction.arms]),
    (``RateCut.Fraction.Pattern.certificate, [``RateCut.Fraction.pull]),
    (``RateCut.Fraction.Site.down, [``RateCut.Fraction.Pattern.certificate, ``RateCut.Fraction.Site.data, ``RateCut.Fraction.Site.tight, ``RateCut.Fraction.Site.line, ``RateCut.Fraction.Site.anchor, ``RateCut.contract]),
    (``RateCut.Fraction.Site.low, [``RateCut.Fraction.Site.tight, ``RateCut.Fraction.Pattern.certificate]),
    (``RateCut.Fraction.Layout.up, [``RateCut.Fraction.Layout.valid, ``RateCut.Fraction.cost]),
    (``Threshold.Repair.tolerance, []),
    (``Threshold.Repair.cost, [``Threshold.Repair.encoder, ``Threshold.Repair.decode, ``Threshold.Repair.cut, ``Threshold.Repair.trim, ``Threshold.Repair.sup_width]),
    (``RateCut.Fraction.Site.up, [``RateCut.Fraction.Layout.up, ``RateCut.Fraction.Site.roof, ``RateCut.Fraction.Site.Roof.sheltered, ``RateCut.Fraction.Site.Roof.row_route, ``RateCut.Fraction.arrange, ``RateCut.Fraction.Frames.extend]),
    (``RateCut.Board.interior_iff, [``RateCut.Board.integer_iff, ``RateCut.Fraction.Site.up, ``RateCut.Fraction.Site.down, ``RateCut.Fraction.penny]),
    (``RateCut.Graph.shift_iff, [``RateCut.Graph.plus_iff]),
    (``RateCut.Board.universal_iff, [``RateCut.Board.integer_iff, ``RateCut.Board.interior_iff, ``RateCut.Fraction.Site.up, ``RateCut.Fraction.Site.down, ``RateCut.Fraction.penny, ``RateCut.Graph.shift_iff, ``RateCut.Board.repeat_iff, ``RateCut.Half.down, ``RateCut.Half.lift, ``RateCut.Clones.equiv, ``RateCut.thinAll, ``RateCut.contract]),
    (``RateCut.Board.universal_low, [``RateCut.Board.interior_low, ``RateCut.Board.integer_low, ``RateCut.Graph.shift_iff]),
    (``RateCut.Frames3.Fitting.toFour, [``RateCut.Frames3.Fitting.convert, ``RateCut.Frames3.Fitting.spread, ``RateCut.Frames3.Narrow.reduced, ``RateCut.Frames3.Narrow.shared, ``RateCut.Frames3.simultaneous, ``RateCut.Frames3.Chart.transport, ``RateCut.Frames3.edges, ``RateCut.Frames3.diagonal, ``RateCut.Frames3.factors, ``RateCut.Frames3.Fitting.descend, ``RateCut.Frames3.Fitting.split]),
    (``RateCut.Frames3.degree_four, [``RateCut.Frames3.mirror_up, ``RateCut.Mirror.down, ``RateCut.Ports.down, ``RateCut.Ports.four, ``RateCut.Frames3.Fitting.convert, ``RateCut.Frames3.Fitting.split, ``RateCut.Ports.descent, ``RateCut.Ports.same_link, ``RateCut.Ports.crosses, ``RateCut.Mirror.spans, ``RateCut.contract]),
    (``RateCut.Frames3.size_four, [``RateCut.Ports.size, ``RateCut.Mirror.vertices, ``RateCut.Mirror.incidences, ``RateCut.Mirror.cross_count, ``RateCut.Mirror.adj_sum]),
    (``RateCut.Fields.same, [``RateCut.Fields.lin_down, ``RateCut.Fields.descend, ``RateCut.Fields.Normal.collect, ``RateCut.Fields.scalars, ``RateCut.Fields.lin_up]),
    (``RateCut.Fields.prime, [``RateCut.Fields.descend, ``RateCut.Fields.rational_tail, ``RateCut.Fields.multiply]),
    (``RateCut.Fields.any_iff_prime, [``RateCut.Fields.prime]),
    (``RateCut.Fields.lower, [``RateCut.Fields.any_broadcast, ``RateCut.Fields.any_iff_prime, ``RateCut.Frames3.Fitting.valid]),
    (``RateCut.Fields.any_four, [``RateCut.Frames3.Fitting.toFour]),
    (``RateCut.Fraction.Forces.pair, [``RateCut.Fraction.merge_valid]),
    (``RateCut.Fraction.Site.reciprocal_up, [``RateCut.Fraction.Dual.lift, ``RateCut.Fraction.Dual.liftFit, ``RateCut.Fraction.Dual.diagonal, ``RateCut.Fraction.Dual.edge, ``RateCut.Fraction.Forces.pair, ``RateCut.Fraction.arrange, ``RateCut.Fraction.Site.Roof.sheltered, ``RateCut.Fraction.frames]),
    (``RateCut.Board.directedThree_iff, [``RateCut.Board.compress_iff, ``RateCut.Board.core_iff, ``RateCut.Board.doubleAt_iff, ``RateCut.Board.unicast_iff]),
    (``RateCut.Board.undirected_spec, [``RateCut.Board.symmetricThree_spec, ``RateCut.Graph.aboveTwo_down, ``RateCut.Graph.aboveTwo_low, ``RateCut.Graph.reciprocal_down, ``RateCut.Fraction.Site.low, ``RateCut.Fraction.Site.down, ``RateCut.Board.directedThree_iff, ``RateCut.Frames3.degree_four]),
    (``RateCut.Board.undirected_up, [``RateCut.Frames3.LinearAt.four_delta, ``RateCut.Frames3.Fitting.toFour, ``RateCut.Ports.covered, ``RateCut.Graph.Covered.shift, ``RateCut.Graph.aboveTwo_up, ``RateCut.Frames3.LinearAt.shift, ``RateCut.Fraction.Site.reciprocal_up]),
    (``RateCut.Board.undirected_any, [``RateCut.Board.undirected_up]),
    (``RateCut.Board.at_three, [``RateCut.Frames3.size_four, ``RateCut.Frames3.degree_four, ``RateCut.Ports.covered]),
    (``RateCut.Board.joint, [``RateCut.Board.undirected_spec, ``RateCut.Board.undirected_up, ``RateCut.Board.undirected_any, ``RateCut.Board.compress_iff, ``RateCut.Board.core_iff, ``RateCut.Frames3.degree_four, ``RateCut.Frames3.Fitting.toFour, ``RateCut.Fraction.Site.down, ``RateCut.Fraction.Site.reciprocal_up, ``RateCut.Fraction.Forces.pair, ``RateCut.Ports.same_link, ``RateCut.Mirror.spans, ``RateCut.contract]),
    (``RateCut.Block.decoder, [``RateCut.Block.factor]),
    (``RateCut.Block.linear_iff, [``RateCut.Block.to_encoder, ``RateCut.Block.from_encoder, ``RateCut.Block.factorization, ``RateCut.Block.decoder, ``RateCut.Frames3.Fitting.valid]),
    (``RateCut.Clones.linear_aux, [``RateCut.Block.avoid, ``RateCut.Block.piece_inj, ``RateCut.Clones.addMasks, ``RateCut.Clones.safe_aux, ``RateCut.Clones.copy_decode, ``RateCut.Clones.key_decode]),
    (``RateCut.Half.linear, [``RateCut.Half.Chart.encode, ``RateCut.Half.Chart.send_valid, ``RateCut.Half.Chart.side_smul, ``RateCut.Half.Chart.data_smul]),
    (``RateCut.Board.linear_unicast, [``RateCut.Block.Rate.clones, ``RateCut.Clones.linear_aux]),
    (``RateCut.Board.linear_double, [``RateCut.Board.linear_unicast, ``RateCut.Board.unicast_frame, ``RateCut.Half.linear]),
    (``RateCut.Board.linear_repeat, [``RateCut.Board.repeatGame, ``RateCut.Board.Many]),
    (``RateCut.Board.linear_core, [``RateCut.Board.linear_repeat, ``RateCut.Board.linear_pad, ``RateCut.Board.linear_reduce, ``RateCut.Board.linear_double]),
    (``RateCut.Board.linear_compress, [``RateCut.Board.linear_isolate, ``RateCut.Board.linear_double]),
    (``RateCut.Board.linear_prepared, [``RateCut.Board.linear_compress, ``RateCut.Board.linear_core, ``RateCut.Board.linear_unicast]),
    (``RateCut.Graph.prepare_linear, [``RateCut.Block.to_encoder, ``RateCut.Board.linear_prepared, ``RateCut.Block.from_encoder]),
    (``RateCut.Graph.prepare_any, [``RateCut.Graph.prepare_linear, ``RateCut.Fields.AnyAt]),
    (``RateCut.Graph.transfer, [``RateCut.Board.joint, ``RateCut.Graph.prepare_linear, ``RateCut.Graph.prepare_any, ``RateCut.Block.factorization, ``RateCut.Block.decoder, ``RateCut.Board.linear_core, ``RateCut.Clones.linear_aux, ``RateCut.Half.linear, ``RateCut.Frames3.Fitting.toFour, ``RateCut.Fraction.Site.reciprocal_up, ``RateCut.contract]),
    (``RateCut.Graph.uniform, [``RateCut.Graph.transfer, ``RateCut.Board.linear_send]),
    (``RateCut.Block.shorten, [``RateCut.Block.dim_quot, ``RateCut.Block.cols_image, ``RateCut.Block.cols_map]),
    (``RateCut.Block.close_box, [``RateCut.Block.Realizes]),
    (``RateCut.Block.profile, [``RateCut.Block.gap, ``RateCut.Block.decoder, ``RateCut.Block.dim_sum]),
    (``RateCut.Block.limit, [``RateCut.Block.close_box, ``RateCut.Block.profile, ``RateCut.Block.Family]),
    (``RateCut.Block.repair_bounds, [``RateCut.Block.dim_sum, ``Threshold.Repair.requests]),
    (``RateCut.Block.extract_at, [``RateCut.Block.limit, ``RateCut.Block.shorten, ``RateCut.Block.repair_bounds, ``Threshold.Repair.tolerance, ``Threshold.Repair.cost, ``Threshold.Repair.encoder, ``Threshold.Repair.cut]),
    (``RateCut.Block.extract, [``RateCut.Block.extract_at]),
    (``RateCut.Board.extract_copies, [``RateCut.Board.one_copy, ``RateCut.Block.extract_at]),
    (``RateCut.Board.extract_core, [``RateCut.Board.extract_copies, ``RateCut.Board.extract_reduce, ``RateCut.Board.extract_double, ``RateCut.Board.extract_unicast, ``RateCut.Board.extract_pad, ``RateCut.Half.main_rank, ``RateCut.Clones.payload]),
    (``RateCut.Fraction.Site.extract_fraction, [``RateCut.Block.extract, ``RateCut.Fraction.Site.tight, ``RateCut.Fraction.Site.data, ``RateCut.Fraction.Pattern.certificate]),
    (``RateCut.Fraction.Layout.linear_up, [``RateCut.Fraction.Layout.valid, ``RateCut.Fraction.Layout.sendLinear, ``RateCut.Fraction.Layout.rawLinear]),
    (``RateCut.Board.family_universal, [``RateCut.Board.extract_universal, ``RateCut.Board.raise_universal, ``RateCut.Board.extract_core, ``RateCut.Fraction.Site.linear_up, ``RateCut.Fraction.Site.extract_fraction]),
    (``RateCut.Board.extract_symmetric, [``RateCut.Graph.extract_target, ``RateCut.Board.extract_compress, ``RateCut.Board.extract_core, ``RateCut.Mirror.extract_graph, ``RateCut.Ports.extract_graph, ``RateCut.Mirror.spans, ``RateCut.Ports.same_link]),
    (``RateCut.Board.family_symmetric, [``RateCut.Board.extract_symmetric, ``RateCut.Board.linear_prepared, ``RateCut.Board.undirected_up]),
    (``RateCut.Graph.exact_linear, [``RateCut.Board.family_symmetric, ``RateCut.Board.family_universal, ``RateCut.Block.fields_iff, ``RateCut.Block.fixed_iff, ``RateCut.Graph.compare_fields, ``RateCut.Fields.any_iff_prime, ``RateCut.Board.universal_iff, ``RateCut.Board.undirected_spec]),
    (``RateCut.Graph.Ordered.cap, [``RateCut.Graph.Ordered.rank, ``RateCut.Block.limit]),
    (``RateCut.Graph.PMlow.broadcast, [``RateCut.Possible.limit, ``RateCut.Limit.meets]),
    (``RateCut.Graph.PMlow.linear, [``RateCut.Block.limit, ``RateCut.Block.fixed_iff]),
    (``RateCut.Graph.PMlow.any, [``RateCut.Block.limit, ``RateCut.Block.fields_iff]),
    (``RateCut.Graph.promises, [``RateCut.Graph.PMlow.shift, ``RateCut.Graph.PMlow.plus, ``RateCut.Graph.PMlow.reciprocal, ``RateCut.Fraction.Site.lowerPM, ``RateCut.Fraction.Site.two, ``RateCut.Graph.HasOrder.shift]),
    (``RateCut.Board.family_direct, [``RateCut.Graph.direct_down, ``RateCut.Graph.direct_upper, ``RateCut.Board.extract_core, ``RateCut.Board.linear_prepared]),
    (``RateCut.Graph.compare_pair, [``RateCut.Board.family_direct, ``RateCut.Graph.direct_iff, ``RateCut.Graph.promises, ``RateCut.Graph.exact_linear, ``RateCut.Graph.Covered.ordered, ``RateCut.Board.unicast_order]),
    (``RateCut.Graph.pair_upper, [``RateCut.Graph.transfer, ``RateCut.Graph.direct_upper, ``RateCut.Board.linear_prepared, ``RateCut.Board.linear_send]),
    (``RateCut.Graph.threshold_pair, [``RateCut.Graph.compare_pair, ``RateCut.Graph.pair_upper, ``RateCut.Graph.floor_gap, ``RateCut.Graph.maximum_of_bound, ``RateCut.Graph.Ordered.cap, ``RateCut.Graph.promises, ``RateCut.Block.extract_at, ``RateCut.Board.extract_symmetric, ``RateCut.Fraction.Layout.linear_up, ``RateCut.Fraction.Site.extract_fraction]),
    (``RateCut.Cert.Paper.operational, [``RateCut.Block.linear_iff, ``RateCut.Block.fields_iff]),
    (``RateCut.Cert.Paper.change_of_threshold, [``RateCut.Cert.Full.build_primitive, ``RateCut.Cert.Full.build_ok, ``RateCut.Cert.Full.outcome, ``RateCut.Cert.Weave.correct, ``RateCut.Cert.Reflect.correct, ``RateCut.Cert.Above.correct, ``RateCut.Cert.Halve.lower_ok, ``RateCut.Graph.linked_spec, ``RateCut.Cert.Rates.unrestricted, ``RateCut.Cert.Rates.fixed, ``RateCut.Cert.Rates.linear]),
    (``RateCut.Cert.Paper.decidable_to_two, [``RateCut.Cert.recognize, ``RateCut.Cert.low_correct]),
    (``RateCut.Cert.Paper.no_separator, [``RateCut.Cert.Paper.no_separator_of_source, ``RateCut.Force.inseparable, ``RateCut.Force.GroupTheorem.hard]),
    (``RateCut.Cert.Paper.not_enumerable, [``RateCut.Cert.Paper.not_enumerable_of_source, ``RateCut.Force.inseparable, ``RateCut.Force.GroupTheorem.hard]),
    (``RateCut.Cert.Paper.decidable_at_three, [``RateCut.Cert.Degree.test, ``RateCut.Cert.Degree.brooks, ``RateCut.Cert.Degree.fractional, ``RateCut.Cert.clique_iff]),
    (``RateCut.Cert.Degree.brooks, [``RateCut.Cert.Subcubic.brooks, ``RateCut.Cert.Subcubic.fill]),
    (``RateCut.Cert.Degree.fractional, [``RateCut.Cert.Subcubic.rich, ``RateCut.Cert.Subcubic.Rest.false, ``RateCut.Cert.Subcubic.few, ``RateCut.Cert.Subcubic.brooks]),
    (``RateCut.Cert.Paper.no_optimality_test, [``RateCut.Cert.Separate.no_optimality_test, ``RateCut.Cert.Full.change_of_threshold, ``RateCut.Optima.exists_gap, ``RateCut.Optima.attach_ok, ``RateCut.Optima.attach_primitive, ``RateCut.Force.inseparable]),
    (``RateCut.Cert.Paper.strict_excess, [``RateCut.Cert.Strict.uniform_of_sides, ``RateCut.Cert.Strict.below_of_test, ``RateCut.Cert.Strict.below_of_uniform, ``RateCut.Cert.Words.correct, ``RateCut.Cert.Grid.correct, ``RateCut.Cert.Solid.fixed, ``RateCut.Cert.Solid.linear, ``RateCut.Cert.Semi.select]),
    (``RateCut.Cert.Separate.at_six, [``RateCut.Cert.DiagramCode.original_ok, ``RateCut.Cert.DiagramCode.original_primitive]),
    (``RateCut.Cert.Paper.no_separator_of_source, [``RateCut.Cert.Promise.holds, ``RateCut.Cert.Promise.ordered_iff, ``RateCut.Cert.Separate.no_separator, ``RateCut.Cert.Separate.feasible_re, ``RateCut.Cert.Full.change_of_threshold]),
    (``RateCut.Cert.Paper.not_enumerable_of_source, [``RateCut.Cert.Separate.no_separator]),
    (``RateCut.Force.GroupTheorem.hard, [``RateCut.Force.SoficGroup.model]),
    (``RateCut.Force.inseparable, [``RateCut.Cert.Separate.at_six, ``RateCut.Force.obstruction, ``RateCut.Force.exists_core, ``RateCut.Force.word_problem_re, ``RateCut.Force.Core.code_primitive]),
    (``RateCut.Optima.exists_gap, [``RateCut.Optima.evens_seven, ``RateCut.Optima.odds_seven, ``RateCut.Optima.evens_nine, ``RateCut.Optima.odds_nine, ``RateCut.Optima.product_bound, ``RateCut.Optima.atMost_pair])]
  for (root, requirements) in targets do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless [`Threshold, `Edge, `LP, `Programs].any (·.isPrefixOf mod) do continue
      count := count + 1
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for n in requirements do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    logInfo m!"checked {count} project constants for {root}, axioms {axioms}"
