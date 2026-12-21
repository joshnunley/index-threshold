# The threshold of two for asymptotic index coding

Verification companion to Joshua Nunley's paper. The intended first release is v1.0.0. The manuscript is distributed separately.

[Proof map](PROOFS.md) · [Exact statements](evidence/statements.txt) · [Dependency checks](evidence/dependencies.txt) · [Reproduction](VERIFY.md)

## What is formalized

In a zero-error index code a receiver must recover a message from the broadcast and the messages it already knows. The principal Lean results use the **infimum** cost for arbitrary encoders and finite alphabets. For any finite list of requests, each message demanded, they do the following.

* Below two the comparison reduces to emptiness, the target and whether any other message can be missing. At two it reduces to a finite labeling. See [Small](Threshold/Small.lean) and [Alignment](Threshold/Alignment.lean).
* Take a nonnegative rational input threshold m/b and a reduced rational target u/(v+1) greater than two. [RateUniversal](Threshold/RateUniversal.lean) constructs a single-unicast graph. The new cost is at least the target. It is at most the target if and only if the old cost is at most m/b. The proof goes from the encoder definitions through both graph constructions. It assumes no external hardness result.
* For linear codes a separate theorem [constructs a repaired encoder](Threshold/Prices.lean) when given explicit dimension estimates. See the map for the hypotheses.

The written proof supplies the reduction on finite descriptions, the external hardness input, the computability conclusions, the extra acyclic, linear and polymatroid promises and the simultaneous treatment of field rates. No certificate, numerical optimization, experiment or computation outside Lean is a hypothesis of a formal result. The companion is not an executable decision procedure.

## Run

With Python 3.10 or later and the pinned Lean toolchain, use a clean checkout of this directory.

```sh
python3 -B verify.py --audit
lake exe cache get
lake env python3 -B verify.py
```

The first command checks saved evidence and deliberately altered examples. Only the last command rebuilds and replays proofs. Use the committed manifest, without updating dependencies. See [VERIFY.md](VERIFY.md) for what the checks establish and what remains trusted.

## Sources and contributions

The integer unicast conversion follows the [working manuscript in anadim/information-theory](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/index-coding/manuscript/paper.tex#L2216-L2273), equation (10b). “AN” in code comments refers to that source. This repository proves the comparison equivalence used here. The numerical undecidability inputs from its Extension 10A are cited in the paper. For the alignment criterion see [Maleki, Cadambe and Jafar](https://arxiv.org/abs/1205.1483) and [Jafar](https://arxiv.org/abs/1301.3106).

Joshua Nunley directed this research. OpenAI Codex (GPT-6) contributed extensively to the mathematics, manuscript, implementation and review. The checks described here are machine checks. No claim about the extent of human review is implied.
