# Sharp logarithmic oscillation for gap 1 of OEIS A286495

Let G(n) be the number of unit gaps among the first n consecutive gaps.
The long-term proportion is 1/3, yet the centered error 3G(n) − n is not
bounded, in either direction. Its logarithmic coefficient is sharp:

- the limsup of (3G(n) − n)/log₄(n) is 1/2;
- the liminf of (3G(n) − n)/log₄(n) is −1/2.

Thus G(n) − n/3 has limsup 1/12 and liminf −1/12 after division by log₂(n).

## Why the error oscillates

Write t(b) for the zero-based Thue–Morse bit. Starting at source position 4,
partition source positions into blocks of 32. The two orientations
(t(b), t(b+1)) determine the gap counts with starting 1 in that block.
The score 3 times the number of unit gaps minus the total number of gaps,
for orientations 00, 01, 10 and 11 respectively, is −1, 0, 1 and −1.

Let E(B) count equal adjacent orientation pairs for positions b < B, and
D(B) = 3E(B) − B. Twice each block score equals
1 − 3[t(b) = t(b+1)] + t(b) − t(b+1).
Summing telescopes, so the total score for B full blocks is
(−D(B) − t(B))/2.

At even input positions an adjacent Thue–Morse pair is always unequal;
at odd positions its equality indicator is the complement of the pair
one scale down. This gives D(2B)=−D(B) and D(2B+1)=−D(B)−1.
Equivalently, a base-four digit 0, 1, 2 or 3 contributes 0, −1, +1 or 0.
With B < 4^k this gives |D(B)| ≤ k. The all-1 and all-2 base-four indices
Uₖ=(4^k−1)/3 and Vₖ=2Uₖ attain D=−k and +k respectively, and in both
cases t is k mod 2. Their block scores are floor(k/2) and −ceil(k/2).

## Passing from blocks to actual consecutive gaps

Every surviving 1 starts exactly one gap. The source prefix ending just
before position p therefore contains precisely the first n gap starts
for some n≤p. Its score is exactly 3G(n)−n. The four omitted initial
positions contribute a constant (equal to 1); a final partial block has
a uniformly bounded score. Conversely, the source cutoff at the (n+1)-st
surviving 1 gives precisely the first n gap starts and is asymptotic to
4n by the established rank-density theorem. Therefore the number of
base-four digits of the block index is at most log₄(n)+O(1).

For positive and negative witnesses from Uₖ and Vₖ, take p=32Uₖ+4 and
32Vₖ+4 respectively. Their scores are 1+floor(k/2) and 1−ceil(k/2).
Their corresponding n tends to infinity because these scores are
unbounded, and n≤p=O(4^k), so log₄(n)≤k+O(1). With the uniform upper
bound this proves both asserted limsup and liminf. The Lean declarations
check the algebraic bounds and witnesses; the last limiting reformulation
uses the elementary logarithmic inequalities just described.

See the [README](README.md) for single-file reproduction. The theorem gapDeviation_quaternary_sharp gives both signs at the same base-four scale, within absolute additive constants.
