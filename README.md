# Gap structure of OEIS A286495

Start with the Thue–Morse word, greedily replace each 1011 by 0, and record the positions of the remaining 1s. Take successive differences of those positions. Two things happen that knowing the average gap cannot tell you:

1. **The 3s and 6s strictly alternate.** If every other gap is erased, the result is 3, 6, 3, 6, … . In every initial segment there are either equally many of each, or exactly one extra 3.
2. **The unit gaps drift logarithmically in both directions.** Let G(n) count gaps of length 1 among the first n gaps. Their fraction tends to 1/3, but G(n) − n/3 is unbounded above and below. Dividing by log₂ n gives limsup +1/12 and liminf −1/12. See [the digit argument](Discrepancy.md) for the distinction between the kernel-checked inequalities and their limiting interpretation.

## Why alternation holds

Begin at input offset 4 (zero-based) and take 32 input symbols at a time. Assign a gap to the block containing its starting 1 in the input. The initial four input positions contribute only gaps 1 and 2. A block and its successor have Thue–Morse orientations 00, 01, 10, or 11. Here are the resulting gaps, keeping **only** 3 and 6:

| Orientation | Retained gaps |
|---|---|
| 00 | 3, 6 |
| 01 | 3, 6, 3, 6 |
| 10 | 3, 6 |
| 11 | 3, 6 |

Every row begins with 3, ends with 6, and alternates internally. So concatenating the rows cannot introduce a repeat. The proof file checks that these local windows correspond to the actual greedy scan, including replacements across block boundaries, and transfers the prefix counts back to gaps indexed by consecutive 1s. Both lengths have positive limiting frequency, so this describes an infinite subsequence.

## What is formally verified?

[GapStructure.lean](GapStructure.lean) is self-contained apart from mathlib. It gives all five frequencies (1/3 for gap 1; 1/6 each for 2, 3, 5, 6), the prefix interlacing inequalities, a uniform logarithmic discrepancy bound, and explicit families of positive and negative witnesses. Look for:

- `exact_gap_frequency` for the limiting gap distribution;
- `gap_three_six_interlace` for the ordering of gaps 3 and 6;
- `gapDeviation_quaternary` and `gapDeviation_opposite_witnesses_exact` for the sharp finite bounds and witnesses.

Use Lean 4.29.0 with mathlib commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. From that mathlib checkout, run `lake env lean /path/to/GapStructure.lean`. The file prints its axiom dependencies. The accepted baseline on Left to Solve is **not** a project review of the stronger results in this repository.

## Scope and credits

The sequence and original question are due to Clark Kimberling: [A286495](https://oeis.org/A286495), [A286493](https://oeis.org/A286493). The [accepted baseline proof](https://github.com/lefttosolve2/open-math-agents/pull/24288) covers the support of the gaps and the limit of the nth position divided by n. The results here concern the *order and fluctuations* of gaps in the transformed word, not factor gaps in the original Thue–Morse word. See Spiegelhofer, [Gaps in the Thue–Morse word](https://arxiv.org/abs/2102.01018), for related but distinct questions.

Prepared using OpenAI Codex (GPT-6) for Sarel Beets. Kernel verification is not peer review. No claim of publication priority is made.
