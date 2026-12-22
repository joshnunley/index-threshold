# The threshold of two for index coding and fractional Haemers bounds

Verification companion to version 2 of Joshua Nunley's paper. This is v2.1.0. The manuscript is distributed separately.

[Proof map](PROOFS.md) · [Exact statements](evidence/statements.txt) · [Dependency checks](evidence/dependencies.txt) · [Reproduction](VERIFY.md)

## What to look at first

[Paper.lean](Programs/Paper.lean) states every numbered theorem and corollary of the paper for adjacency matrices, with rates as real numbers. Theorem 2 is proved as stated, including the algorithm that returns both graphs. So are the decidable cases of Theorem 1, for thresholds at most two and for missing degree at most three, and the corollary on strict excess. The failure of enumerability above two and the corollary on fixed optima are derived from one explicit hypothesis, [`Force.GroupTheorem`](Programs/Printed.lean). It says that some finitely presented, torsion-free, sofic group has an undecidable word problem. This is a published theorem, [Kühne and Yashfe, Theorem 2.11](https://arxiv.org/abs/2206.03465v3), stated with the definition of a sofic group printed there. Lean does not prove it.

The rest of this page describes the comparison itself.

An index code must let each receiver recover its message from the broadcast and its side information. An arc of a **missing graph** records one unknown message. The paper uses the complementary graph for side information and for fractional Haemers bounds. All rate comparisons are about infima over block lengths.

* [The paired comparison](Threshold/RankUniform.lean) is the main result. `RateCut.Graph.threshold_pair` takes the original graph, m/b ≥ 0, a reduced target q = u/(v+1) > 2 and any positive tolerance. It gives one positive number of contractions for the directed graph H and the symmetric graph S. Both have polymatroid lower bound q, maximum acyclic size ⌊q⌋, and linear rate at most q plus the tolerance over **every** field. [PairResult](Threshold/RankPair.lean) includes both directions of the comparison over each field, over varying fields and over varying prime fields. For arbitrary encoders it includes equivalence for H and the implication from S back to the original graph.
* [Extraction](Threshold/RankExtract.lean) starts from operational linear encoders. The [proof map](PROOFS.md) explains where the rank hypotheses of the linear lemma come from in each application. No approximating sequence has to stay over one field.
* [Small graphs and rates](Threshold/Small.lean) and [alignment](Threshold/Alignment.lean) reduce unrestricted comparison at or below two to finite tests.
* [Directed transfer](Threshold/RateUniversal.lean) takes an input threshold m/b and a reduced target q = u/(v+1) > 2. It constructs a directed single-unicast graph of cost at least q. Its cost is at most q exactly when the input cost is at most m/b. The proof works from arbitrary finite encoders, including extraction of actual codes.
* [Transfer from the input](Threshold/BlockTransfer.lean) supplies the quantitative forward estimate. For a field rate at most m/b + ρ on the original graph, where ρ ≥ 0, the undirected graph has rate at most q + 3bρ/2ʲ with j extra contractions. The limiting implication at ρ = 0 also holds when the field varies. The converse from q to m/b allows unrestricted encoders. [The uniform theorem](Threshold/BlockTolerance.lean) chooses one positive j giving the desired tolerance for all fields.
* [Joint undirected theorem](Threshold/Joint.lean) constructs a simple undirected graph S for the same comparison. It proves the lower bound q and the unrestricted converse back to the original input. For the forward implication the hypothesis concerns a directed intermediate graph D at three. A field rate at most 3 + δ on D gives at most q + 3δ on S for δ ≥ 0. The same S works simultaneously for all fields, and the proof also treats the infimum over fields. At three each vertex lacks at most four other messages.
* [Field comparison](Threshold/FieldComparison.lean) covers specialization, the relation to finite-alphabet codes, and varying fields. [Linear repair](Threshold/Prices.lean) produces a valid linear encoder under explicit dimension hypotheses.

The external theorem enters as a named hypothesis. The file layout and version number alone do not identify a proof snapshot. Use the commit or the archive digest. The package does not establish undecidability from first principles, since the theorem on groups is assumed.

## Run

Use Python 3.10 or later, the pinned Lean toolchain and a clean checkout. The first command checks saved evidence and deliberately altered examples. The last command also builds from scratch and runs the kernel replay.

```sh
python3 -B verify.py --audit
lake exe cache get
lake env python3 -B verify.py
```

For the optional standalone finite examples run `python3 -B scripts/examples.py`. They also run during the full replay. See [VERIFY.md](VERIFY.md) for expected outcomes and the trust boundary.

## Attribution

The clone conversion uses the [working manuscript in anadim/information-theory](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/index-coding/manuscript/paper.tex#L2216-L2273), equation (10b). The all-field application in the paper also uses [the witnesses for equation (10c)](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/index-coding/manuscript/paper.tex#L2310-L2347). “AN” in comments refers to that manuscript. The hard instances at six are also from there. The diagram and its linear codes are in Section 5.7, and the proof that a trivial word forces rate above six follows Section 5.8 up to the last step. Lean checks this argument in full, so no unproved statement of that manuscript is assumed. The graphs for the corollary on fixed optima are different from the ones there, but the product bound for a graph and its complement is used in the same way in its Appendix A.3. For the alignment criterion see [Maleki, Cadambe and Jafar](https://arxiv.org/abs/1205.1483) and [Jafar](https://arxiv.org/abs/1301.3106). For field conventions and specialization see [Bukh and Cox](https://arxiv.org/abs/1802.00476) and [Ganz, Lemma 3.2 and Proposition 7.3](https://hexagonmath.org/pdf/2612.03090v1).

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed extensively to the mathematics, manuscript, implementation and review. Claude (Anthropic) formalized the statements that v2.0.0 left as written results (43 of 262 modules, listed at the end of the [proof map](PROOFS.md)), working in part from the written proofs by Codex, which wrote the other modules. Claude also wrote Sections 7 and 8.3 of the paper, following the outline and method of the working manuscript above. The checks here are machine checks. No claim about the extent of human review is implied.
