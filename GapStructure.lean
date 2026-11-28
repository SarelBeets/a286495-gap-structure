import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

section
-- Core
/-!
# OEIS A286495: gaps in {1,2,3,5,6} and a(n)/n -> 3

Source: https://oeis.org/A286495 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @jleguina.

Entry (Clark Kimberling, May 11 2017), offset 1: Positions of 1 in A286493. Comment: a(n) - a(n-1) is in {1,2,3,5,6} for n>=2.
Conjecture: a(n)/n -> 3. Data: 2, 3, 5, 8, 9, 14, 20, 21, ...
A286493 (Clark Kimberling, May 11 2017): {1011->0}-transform of the Thue-Morse word A010060.
Its program: w1 = StringReplace[w, {1011 -> 0}] with w the Thue-Morse word.
A010060 (offset 0): the Thue-Morse sequence 0, 1, 1, 0, 1, 0, 0, 1, ..., a(n) = A000120(n) mod 2.

Formalization notes:
* t(n) is the parity of the number of 1s in the binary expansion of n (A010060, offset 0).
* The transform is StringReplace with the single rule 1011 -> 0 applied to the infinite word t:
  read from the left, at each position a 1011 starting there is replaced by 0 and skipped, any
  other letter is copied. `pos k` is the position of t read for the output letter k.
* `w` is the transform indexed from 0, and `a n` adds 1 to the 0-based index of the n-th 1 of
  `w`, so positions count from 1 as in the entry; `Nat.nth` counts its argument from 0.
* `main` is the conjunction of both statements of the excerpt: a(n) - a(n-1) is one of 1, 2, 3, 5 or 6
  for every n >= 2, and a(n)/n tends to 3 as a limit of real numbers.
-/

namespace OMA.S_oeis_a286495

open Filter Topology

/-- The Thue-Morse word A010060 (offset 0): t(n) is the parity of the number of 1s in the binary
expansion of n. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).count 1 % 2

/-- The scan of StringReplace with the rule 1011 -> 0 on the infinite word t, read from the left:
`pos k` is the position of t at which the output letter k (from 0) is produced; if 1011 starts
there it is replaced by 0 and skipped, otherwise the letter is copied. -/
def pos : ℕ → ℕ
  | 0 => 0
  | k + 1 => if tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1
      then pos k + 4 else pos k + 1

/-- A286493 (0-indexed): the k-th letter of the {1011 -> 0}-transform of the Thue-Morse word. -/
def w (k : ℕ) : ℕ :=
  if tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 1 ∧ tm (pos k + 3) = 1 then 0
  else tm (pos k)

/-- A286495(n): the position, counted from 1 as in the entry, of the n-th 1 of A286493. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => w k = 1) (n - 1) + 1


theorem tm_lt (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by decide)
theorem tm_even (n : ℕ) : tm (2*n) = tm n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold tm
    rw [Nat.digits_of_two_le_of_pos (by decide) (by omega : 0 < 2*(n+1))]
    simp
theorem tm_odd (n : ℕ) : tm (2*n+1) = 1-tm n := by
  unfold tm
  rw [Nat.digits_of_two_le_of_pos (by decide) (by omega : 0 < 2*n+1)]
  rw [show (2*n+1)/2 = n by omega]
  simp
  omega
end OMA.S_oeis_a286495
end

section
-- Counts
namespace OMA.S_oeis_a286495
def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f n

abbrev matchAt (t : ℕ → ℕ) (i : ℕ) :=
  t i = 1 ∧ t (i+1) = 0 ∧ t (i+2) = 1 ∧ t (i+3) = 1

def matchBit (t : ℕ → ℕ) (i : ℕ) := if matchAt t i then 1 else 0

end OMA.S_oeis_a286495
end

section
-- Bridge
namespace OMA.S_oeis_a286495

private theorem no_even_mark (q : ℕ) : ¬ matchAt tm (2*q) := by
  rintro ⟨_, _, h₂, h₃⟩
  rw [show 2*q+2 = 2*(q+1) by omega, tm_even] at h₂
  rw [show 2*q+3 = 2*(q+1)+1 by omega, tm_odd, h₂] at h₃
  contradiction

private theorem marks_after (i : ℕ) (h : matchAt tm i) :
    matchBit tm (i+1) = 0 ∧ matchBit tm (i+2) = 0 ∧ matchBit tm (i+3) = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have one : ¬ matchAt tm (i+1) := by
    rintro ⟨hh, _⟩
    omega
  have two : ¬ matchAt tm (i+2) := by
    rintro ⟨_, hh, _⟩
    exact (by omega : ¬ tm (i+3) = 0) hh
  have three : ¬ matchAt tm (i+3) := by
    have hi : i % 2 ≠ 0 := by
      intro he
      exact no_even_mark (i/2) (by simpa [show 2*(i/2)=i by omega] using
        (show matchAt tm i from ⟨h₀,h₁,h₂,h₃⟩))
    rw [show i+3=2*((i+3)/2) by omega]
    exact no_even_mark _
  simp [matchBit, one, two, three]

theorem scan_accounting (k : ℕ) :
    pos k = k + 3 * prefixSum (matchBit tm) (pos k) ∧
    prefixSum w k + 3 * prefixSum (matchBit tm) (pos k) = prefixSum tm (pos k) := by
  induction k with
  | zero => simp [pos,prefixSum]
  | succ k ih =>
    by_cases h : matchAt tm (pos k)
    · have hm : matchBit tm (pos k) = 1 := by simp [matchBit, h]
      obtain ⟨ha,hb,hc⟩ := marks_after _ h
      have hs : pos (k+1) = pos k + 4 := if_pos h
      have hw : w k = 0 := if_pos h
      obtain ⟨a,b,c,d⟩ := h
      rw [hs]
      simp only [prefixSum, hw, hm, ha, hb, hc, a, b, c, d]
      omega
    · have hs : pos (k+1) = pos k + 1 := if_neg h
      have hw : w k = tm (pos k) := if_neg h
      have hm : matchBit tm (pos k) = 0 := by simp [matchBit, h]
      rw [hs]
      simp only [prefixSum, hw, hm]
      omega

theorem count_w_eq (k : ℕ) : Nat.count (fun i => w i = 1) k = prefixSum w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : w k < 2 := by unfold w; split <;> first | decide | apply tm_lt
    rw [Nat.count_succ, ih]
    simp only [prefixSum]
    split <;> omega
end OMA.S_oeis_a286495
end

section
-- Gap
namespace OMA.S_oeis_a286495

def hit (t : ℕ → ℕ) (p : ℕ) : Bool :=
  decide (t p = 1 ∧ t (p+1) = 0 ∧ t (p+2) = 1 ∧ t (p+3) = 1)

def advance (t : ℕ → ℕ) (p : ℕ) : ℕ := p + if hit t p then 4 else 1

def output (t : ℕ → ℕ) (p : ℕ) : ℕ := if hit t p then 0 else t p

def scan (t : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n+1 => advance t (scan t p n)

-- Consecutive aligned blocks of length 32 are either the base block or its complement.
def localWord (x y i : ℕ) : ℕ :=
  if i < 32 then (x + tm i) % 2 else (y + tm (i-32)) % 2

def gapOk (t : ℕ → ℕ) (p d : ℕ) : Bool :=
  (output t (scan t p d) == 1) &&
    ((List.range d).drop 1).all (fun e => output t (scan t p e) != 1)

private def gaps : List ℕ := [1,2,3,5,6]

-- Within six scan steps, each starting offset has enough lookahead in these two blocks.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_gap (x y : Fin 2) (p : Fin 32) :
    output (localWord x y) p = 1 →
    gaps.any (gapOk (localWord x y) p) = true :=
  (by decide : ∀ (x y : Fin 2) (p : Fin 32),
    output (localWord x y) p = 1 →
    gaps.any (gapOk (localWord x y) p) = true) x y p

theorem tm_block (m b i : ℕ) (hi : i < 2^m) :
    tm (2^m*b+i) = (tm b + tm i) % 2 := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero] at hi ⊢
    have : i = 0 := by omega
    subst i
    have hzero : tm 0 = 0 := by decide
    simpa [hzero] using (Nat.mod_eq_of_lt (tm_lt b)).symm
  | succ m ih =>
    have hp : i / 2 < 2 ^ m := by rw [pow_succ] at hi; omega
    have hh := ih (i/2) hp
    have hparity : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
    rcases hparity with h | h
    · conv_lhs => rw [show 2^(m+1)*b+i = 2*(2^m*b+i/2) by rw [pow_succ, Nat.mul_right_comm]; omega]
      rw [tm_even, hh]
      have ht : tm i = tm (i/2) := by nth_rewrite 1 [h]; exact tm_even _
      rw [ht]
    · conv_lhs => rw [show 2^(m+1)*b+i = 2*(2^m*b+i/2)+1 by rw [pow_succ, Nat.mul_right_comm]; omega]
      rw [tm_odd, hh]
      have ht : tm i = 1 - tm (i/2) := by nth_rewrite 1 [h]; exact tm_odd _
      rw [ht]
      have := tm_lt b
      have := tm_lt (i/2)
      omega

theorem localWord_correct (b i : ℕ) (hi : i < 64) :
    tm (32*b+i) = localWord (tm b) (tm (b+1)) i := by
  unfold localWord
  split
  · exact tm_block 5 b i (by assumption)
  · rw [show 32*b+i = 32*(b+1)+(i-32) by omega]
    exact tm_block 5 (b+1) (i-32) (by omega)

theorem pos_scan (k n : ℕ) : pos (k+n) = scan tm (pos k) n := by
  induction n with
  | zero => simp [scan]
  | succ n =>
    rw [← Nat.add_assoc]
    simp [pos, scan, advance, hit, *]
    split <;> rfl

theorem output_w (k : ℕ) : output tm (pos k) = w k := by
  simp [output, hit, w]

theorem hit_local (b p : ℕ) (hp : p+3 < 64) :
    hit tm (32*b+p) = hit (localWord (tm b) (tm (b+1))) p := by
  simp only [hit, Nat.add_assoc, localWord_correct b p (by omega),
    localWord_correct b (p+1) (by omega), localWord_correct b (p+2) (by omega),
    localWord_correct b (p+3) (by omega)]

theorem output_local (b p : ℕ) (hp : p+3 < 64) :
    output tm (32*b+p) = output (localWord (tm b) (tm (b+1))) p := by
  simp [output, hit_local b p hp, localWord_correct b p (by omega)]

theorem scan_bound (t : ℕ → ℕ) (p n : ℕ) : scan t p n ≤ p+4*n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    dsimp [scan, advance]
    split <;> omega

theorem scan_local (b p n : ℕ) (hp : p+4*n+3 < 64) :
    scan tm (32*b+p) n = 32*b+scan (localWord (tm b) (tm (b+1))) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scan, advance, ih (by omega)]
    rw [hit_local b _ (by have := scan_bound (localWord (tm b) (tm (b+1))) p n; omega)]
    omega

/-- The first following 1 occurs at one of the five allowed distances. -/
theorem next_gap (k : ℕ) (hk : w k = 1) :
    ∃ d ∈ ([1,2,3,5,6] : List ℕ), w (k+d)=1 ∧ ∀ e, 0<e → e<d → w (k+e) ≠ 1 := by
  let b := pos k / 32
  let p := pos k % 32
  have hp : p < 32 := Nat.mod_lt _ (by decide)
  have hpos : pos k = 32*b+p := by dsimp [b,p]; omega
  have heq (n : ℕ) (hn : n ≤ 6) :
      w (k+n) = output (localWord (tm b) (tm (b+1))) (scan (localWord (tm b) (tm (b+1))) p n) := by
    rw [← output_w, pos_scan, hpos, scan_local b p n (by omega)]
    exact output_local b _ (by have := scan_bound (localWord (tm b) (tm (b+1))) p n; omega)
  have hf := finite_gap ⟨tm b, tm_lt b⟩ ⟨tm (b+1), tm_lt _⟩ ⟨p,hp⟩ (by simpa [scan] using (heq 0 (by decide)).symm.trans (by simpa using hk))
  obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp hf
  have hd6 : d ≤ 6 := by simp [gaps] at hd; omega
  refine ⟨d, hd, ?_, ?_⟩
  · simp only [gapOk, Bool.and_eq_true, beq_iff_eq] at hc
    rw [heq d hd6]
    exact hc.1
  · intro e he hed
    simp only [gapOk, Bool.and_eq_true, List.all_eq_true] at hc
    have he_mem : e ∈ (List.range d).drop 1 := by
      cases d with
      | zero => omega
      | succ d =>
        simp only [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map, List.mem_range]
        exact ⟨e-1, by omega, by omega⟩
    rw [heq e (by omega)]
    simpa using hc.2 _ he_mem

end OMA.S_oeis_a286495
end

section
-- Indexing
open Filter Topology

namespace A286495

/-- Transfer a bound on gaps between successive hits to the one-based enumeration. -/
theorem indexed_gaps {p : ℕ → Prop} (hp : {n | p n}.Infinite)
    (hg : ∀ i j, p i → p j → i < j → (∀ k, i < k → k < j → ¬ p k) →
      j-i ∈ ([1,2,3,5,6] : List ℕ)) :
    ∀ n : ℕ, 2 ≤ n →
      ((Nat.nth p (n-1)+1) - (Nat.nth p (n-1-1)+1)) ∈ ([1,2,3,5,6] : List ℕ) := by
  intro n hn
  have hs : n - 1 = (n - 1 - 1) + 1 := by omega
  simp only [Nat.add_sub_add_right]
  refine hg _ _ (Nat.nth_mem_of_infinite hp _) (Nat.nth_mem_of_infinite hp _) ?_ ?_
  · exact Nat.nth_strictMono hp (by omega)
  · intro k hk hlt hpk
    rw [hs] at hlt
    exact (not_le_of_gt hk) (Nat.le_nth_of_lt_nth_succ hlt hpk)

/-- Positive prefix density guarantees infinitely many hits. -/
theorem infinite_of_density {p : ℕ → Prop} [DecidablePred p]
    (hd : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 (1/3))) :
    {n | p n}.Infinite := by
  intro hf
  have hlarge : ∀ᶠ n : ℕ in atTop, (1/4 : ℝ) < (Nat.count p n : ℝ) / n :=
    hd.eventually_const_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  let n := max N (4 * hf.toFinset.card + 1)
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < 4 * hf.toFinset.card + 1) (le_max_right ..)
  have hratio := hN n (le_max_left ..)
  have hcard : (Nat.count p n : ℝ) ≤ hf.toFinset.card := by
    exact_mod_cast Nat.count_le_card hf n
  have hx : (4 * hf.toFinset.card : ℝ) < n := by
    exact_mod_cast (show 4 * hf.toFinset.card < n from
      Nat.lt_of_succ_le (le_max_right ..))
  have hdiv := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hratio
  linarith

/-- Invert the positive density at prefix lengths ending at the n-th hit. -/
theorem indexed_limit {p : ℕ → Prop} [DecidablePred p]
    (hd : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 (1/3))) :
    Tendsto (fun n : ℕ => ((Nat.nth p (n-1)+1 : ℕ) : ℝ) / n) atTop (𝓝 3) := by
  have hp := infinite_of_density hd
  have hs : Tendsto (fun n : ℕ => n-1) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m+1, fun n hn => by omega⟩
  have hnth : Tendsto (fun k : ℕ => Nat.nth p k + 1) atTop atTop :=
    (show StrictMono (fun k => Nat.nth p k + 1) from
      fun _ _ h => Nat.add_lt_add_right (Nat.nth_strictMono hp h) 1).tendsto_atTop
  have hc := hd.comp (hnth.comp hs)
  have hi := hc.inv₀ (by norm_num : (1/3 : ℝ) ≠ 0)
  norm_num at hi
  refine hi.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Nat.count_nth_succ_of_infinite hp, Nat.sub_add_cancel hn, Nat.cast_add,
    Nat.cast_one]

end A286495
end

section
-- Assemble
open Filter Topology

namespace OMA.S_oeis_a286495

/-- A sublinear discrepancy gives density one third. -/
theorem density_of_discrepancy {p : ℕ → Prop} [DecidablePred p]
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |3 * (Nat.count p n : ℝ) - n| ≤ ε * n + C) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 (1/3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := hd ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C/ε))
  refine ⟨N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := (lt_of_le_of_lt (le_max_left ..) hN).trans_le hnR
  have hsmall : C < ε * n := by
    have hc : C / ε < (n : ℝ) := (lt_of_le_of_lt (le_max_right ..) hN).trans_le hnR
    nlinarith [(div_lt_iff₀ hε).mp hc]
  rw [Real.dist_eq, abs_lt]
  have hb := abs_le.mp (hC n)
  constructor
  · have hdiv : (1/3 : ℝ) - ε < (Nat.count p n : ℝ) / n := by
      apply (lt_div_iff₀ hpos).mpr
      nlinarith [mul_pos hε hpos]
    linarith
  · have hdiv : (Nat.count p n : ℝ) / n < (1/3 : ℝ) + ε := by
      apply (div_lt_iff₀ hpos).mpr
      nlinarith [mul_pos hε hpos]
    linarith

/-- Complete the upstream conclusion once the scan discrepancy is bounded. -/
theorem assemble
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((3 * prefixSum w n : ℕ) : ℝ) - n| ≤ ε * n + C) :
    (∀ n, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨
      a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 5 ∨ a n - a (n - 1) = 6) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 3) := by
  have hden : Tendsto (fun n : ℕ => (Nat.count (fun i => w i = 1) n : ℝ) / n)
      atTop (𝓝 (1/3)) := by
    apply density_of_discrepancy
    intro ε hε
    obtain ⟨C, hC⟩ := hd ε hε
    refine ⟨C, fun n => ?_⟩
    simpa [Nat.cast_mul, count_w_eq] using hC n
  have hinf := A286495.infinite_of_density hden
  constructor
  · intro n hn
    have hg := A286495.indexed_gaps hinf (fun i j hi hj hij hnext => by
      obtain ⟨d, hd, hhit, hgap⟩ := next_gap i hi
      have hpos : 0 < d := by simp at hd; omega
      have heq : j = i + d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hgap (j-i) (by omega) (by omega)) (by
            simpa [show i + (j-i) = j by omega] using hj)
        · exact hnext (i+d) (by omega) hgt hhit
      rwa [heq, Nat.add_sub_cancel_left]) n hn
    simpa [a, List.mem_cons, eq_comm, or_assoc] using hg
  · exact A286495.indexed_limit hden

end OMA.S_oeis_a286495
end

section
-- Density
namespace OMA.S_oeis_a286495

section AbstractWord

variable (t : ℕ → ℕ)
variable (even : ∀ n, t (2*n) = t n)
variable (odd : ∀ n, t (2*n+1) = 1-t n)
variable (ltTwo : ∀ n, t n < 2)

def eqPair (t : ℕ → ℕ) (i : ℕ) := if t i = t (i+1) then 1 else 0

def zeroPair (t : ℕ → ℕ) (i : ℕ) := if t i = 0 ∧ t (i+1) = 0 then 1 else 0

include even odd ltTwo

lemma eqPair_even (n : ℕ) : eqPair t (2*n) = 0 := by
  unfold eqPair
  rw [even, odd, if_neg]
  have := ltTwo n
  omega

lemma eqPair_odd (n : ℕ) : eqPair t (2*n+1) = 1 - eqPair t n := by
  have h : 2*n+1+1 = 2*(n+1) := by omega
  unfold eqPair
  rw [h, even, odd]
  have ha := ltTwo n
  have hb := ltTwo (n+1)
  split_ifs <;> omega

lemma prefix_eqPair_even (n : ℕ) : prefixSum (eqPair t) (2*n) = n - prefixSum (eqPair t) n := by
  have bounded : ∀ m, prefixSum (eqPair t) m ≤ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [prefixSum]
      have h : eqPair t m ≤ 1 := by unfold eqPair; split_ifs <;> omega
      omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [prefixSum]
    rw [eqPair_even t even odd ltTwo, eqPair_odd t even odd ltTwo, ih]
    have hb := bounded n
    by_cases h : t n = t (n+1)
    · have : eqPair t n = 1 := by simp [eqPair,h]
      omega
    · have : eqPair t n = 0 := by simp [eqPair,h]
      omega

lemma prefix_eqPair_odd (n : ℕ) : prefixSum (eqPair t) (2*n+1) = n - prefixSum (eqPair t) n := by
  simp only [prefixSum]
  rw [prefix_eqPair_even t even odd ltTwo, eqPair_even t even odd ltTwo, Nat.add_zero]

lemma prefix_ones_even (n : ℕ) : prefixSum t (2*n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [prefixSum]
    rw [even, odd, ih]
    have := ltTwo n
    omega

lemma prefix_ones_odd (n : ℕ) : prefixSum t (2*n+1) = n + t n := by
  simp only [prefixSum]
  rw [even, prefix_ones_even t even odd ltTwo]

omit even odd in
lemma zeroPair_identity (n : ℕ) : 2 * prefixSum (zeroPair t) n + prefixSum t n +
    prefixSum t (n+1) = prefixSum (eqPair t) n + n + t 0 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum] at ih ⊢
    have h : 2 * zeroPair t n + t n + t (n+1) = eqPair t n + 1 := by
      unfold zeroPair eqPair
      have ha := ltTwo n
      have hb := ltTwo (n+1)
      split_ifs <;> omega
    omega

omit ltTwo in
lemma matches_even (n : ℕ) : matchBit t (2*n) = 0 := by
  have h₂ : 2*n+2 = 2*(n+1) := by omega
  have h₃ : 2*n+3 = 2*(n+1)+1 := by omega
  unfold matchBit matchAt
  rw [h₂, h₃, even (n+1), odd (n+1), if_neg]
  omega

lemma matches_odd (n : ℕ) : matchBit t (2*n+1) = zeroPair t n := by
  have h₁ : 2*n+1+1 = 2*(n+1) := by omega
  have h₂ : 2*n+1+2 = 2*(n+1)+1 := by omega
  have h₃ : 2*n+1+3 = 2*(n+2) := by omega
  unfold matchBit matchAt zeroPair
  rw [h₁,h₂,h₃,even,even,odd,odd]
  have ha := ltTwo n
  have hb := ltTwo (n+1)
  have hc := ltTwo (n+2)
  have hno : ¬ (t n = 0 ∧ t (n+1) = 0 ∧ t (n+2) = 0) := by
    rintro ⟨hₙ,hₛ,hₛ₂⟩
    by_cases hn : n % 2 = 0
    · rw [show n = 2*(n/2) by omega, even] at hₙ
      rw [show n+1 = 2*(n/2)+1 by omega, odd] at hₛ
      omega
    · rw [show n+1 = 2*(n/2+1) by omega, even] at hₛ
      rw [show n+2 = 2*(n/2+1)+1 by omega, odd] at hₛ₂
      omega
  split_ifs <;> omega

lemma prefix_matches_even (n : ℕ) : prefixSum (matchBit t) (2*n) = prefixSum (zeroPair t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [prefixSum]
    rw [matches_even t even odd, matches_odd t even odd ltTwo, ih, Nat.add_zero]

open Filter Topology

def pairError (t : ℕ → ℕ) (n : ℕ) : ℝ := 3*(prefixSum (eqPair t) n : ℝ) - n

lemma pairError_step (n : ℕ) : |pairError t n| ≤ |pairError t (n/2)| + 1 := by
  let m := n / 2
  have hm : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hb : prefixSum (eqPair t) m ≤ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [prefixSum]
      have h : eqPair t m ≤ 1 := by unfold eqPair; split_ifs <;> omega
      omega
  change |pairError t n| ≤ |pairError t m| + 1
  rcases hm with hm | hm
  · have hs := prefix_eqPair_even t even odd ltTwo m
    rw [hm, pairError, hs, Nat.cast_sub hb]
    have h : 3*((m : ℝ) - prefixSum (eqPair t) m) - ↑(2*m) = -pairError t m := by
      simp [pairError]
      ring
    rw [h, abs_neg]
    linarith
  · have hs := prefix_eqPair_odd t even odd ltTwo m
    rw [hm, pairError, hs, Nat.cast_sub hb]
    have h : 3*((m : ℝ) - prefixSum (eqPair t) m) - ↑(2*m+1) = -pairError t m + (-1) := by
      simp [pairError]
      ring
    rw [h]
    simpa using abs_add_le (-pairError t m) (-1)

lemma pairError_sublinear (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |pairError t n| ≤ ε*n + C := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε + 2)
  let C := ∑ k ∈ Finset.range (N+1), |pairError t k|
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · have hC : |pairError t n| ≤ C :=
        Finset.single_le_sum (fun k _ => abs_nonneg (pairError t k)) (Finset.mem_range.mpr (by omega))
      linarith [mul_nonneg he.le (Nat.cast_nonneg n)]
    · have hq : n/2 < n := by omega
      have hk := ih (n/2) hq
      have hstep := pairError_step t even odd ltTwo n
      have htwo : (2 : ℝ) * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      have hgt : (N : ℝ) < n := by exact_mod_cast (Nat.lt_of_not_ge hn)
      have hε : (2 : ℝ) < ε * n := by
        rw [mul_comm]
        apply (div_lt_iff₀ he).mp
        linarith
      nlinarith
lemma prefix_ones_error (n : ℕ) : |2*(prefixSum t n : ℝ)-n| ≤ 1 := by
  have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  generalize n/2 = m at hn
  rcases hn with hn | hn
  · rw [hn, prefix_ones_even t even odd ltTwo]
    push_cast
    simp
  · rw [hn, prefix_ones_odd t even odd ltTwo]
    have h : (t m : ℝ) ≤ 1 := by exact_mod_cast (show t m ≤ 1 from Nat.le_of_lt_succ (ltTwo m))
    have hzero : (0:ℝ) ≤ t m := Nat.cast_nonneg _
    push_cast
    rw [abs_le]
    constructor <;> linarith

lemma match_error (n : ℕ) : |12*(prefixSum (matchBit t) n : ℝ)-n|
    ≤ 2*|pairError t (n/2)|+7 := by
  let m := n/2
  have hm : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hrange : 2*m ≤ n ∧ n ≤ 2*m+1 := by omega
  have hh : prefixSum (matchBit t) n = prefixSum (zeroPair t) m := by
    rcases hm with hm | hm
    · rw [hm, prefix_matches_even t even odd ltTwo]
    · rw [hm]
      simp only [prefixSum]
      rw [matches_even t even odd, prefix_matches_even t even odd ltTwo, Nat.add_zero]
  have hp : prefixSum t m + prefixSum t (m+1) = m + t (m/2) := by
    have hm2 : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
    generalize m/2 = j at *
    rcases hm2 with h | h
    · rw [h, prefix_ones_even t even odd ltTwo, prefix_ones_odd t even odd ltTwo]
      omega
    · rw [h, show 2*j+1+1 = 2*(j+1) by omega, prefix_ones_odd t even odd ltTwo,
        prefix_ones_even t even odd ltTwo]
      omega
  have hZ := zeroPair_identity t ltTwo m
  have hI : 2*(prefixSum (zeroPair t) m : ℝ) + t (m/2) =
      prefixSum (eqPair t) m + t 0 := by
    have h : 2*prefixSum (zeroPair t) m + t (m/2) = prefixSum (eqPair t) m + t 0 := by omega
    exact_mod_cast h
  have hlo : (2 : ℝ)*m ≤ n := by exact_mod_cast hrange.1
  have hhi : (n : ℝ) ≤ 2*(m : ℝ)+1 := by exact_mod_cast hrange.2
  have hzero : (0:ℝ) ≤ t 0 := Nat.cast_nonneg _
  have hone : (t 0:ℝ) ≤ 1 := by exact_mod_cast (show t 0 ≤ 1 from Nat.le_of_lt_succ (ltTwo 0))
  have hmid : (0:ℝ) ≤ t (m/2) := Nat.cast_nonneg _
  have hmid1 : (t (m/2):ℝ) ≤ 1 := by exact_mod_cast (show t (m/2) ≤ 1 from Nat.le_of_lt_succ (ltTwo (m/2)))
  change |12*(prefixSum (matchBit t) n : ℝ)-n| ≤ 2*|pairError t m|+7
  rw [hh, abs_le]
  simp only [pairError]
  constructor
  · linarith [neg_abs_le (3*(prefixSum (eqPair t) m : ℝ)-m)]
  · linarith [le_abs_self (3*(prefixSum (eqPair t) m : ℝ)-m)]

theorem abstract_density_discrepancy (p out : ℕ → ℕ)
    (hp : ∀ k, p k = k + 3*prefixSum (matchBit t) (p k))
    (hout : ∀ k, prefixSum out k + 3*prefixSum (matchBit t) (p k) = prefixSum t (p k))
    (hpBound : ∀ k, p k ≤ 4*k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, |3*(prefixSum out k : ℝ)-k| ≤ ε*k + C := by
  obtain ⟨C,hC⟩ := pairError_sublinear t even odd ltTwo (ε/2) (by positivity)
  refine ⟨C+5, fun k => ?_⟩
  have hhalf : ((p k/2 : ℕ):ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show p k/2 ≤ 2*k from by have := hpBound k; omega)
  have hpair := hC (p k/2)
  have herr := match_error t even odd ltTwo (p k)
  have hones := prefix_ones_error t even odd ltTwo (p k)
  have hpin : (p k : ℝ) = (k : ℝ) + 3*(prefixSum (matchBit t) (p k) : ℝ) := by exact_mod_cast hp k
  have houtR : (prefixSum out k : ℝ) + 3*(prefixSum (matchBit t) (p k) : ℝ)
      = prefixSum t (p k) := by exact_mod_cast hout k
  rw [abs_le] at herr hones ⊢
  constructor <;> nlinarith
end AbstractWord

theorem density_discrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, |3*(prefixSum w k : ℝ)-k| ≤ ε*k + C := by
  apply abstract_density_discrepancy tm tm_even tm_odd tm_lt pos w
    (fun k => (scan_accounting k).1) (fun k => (scan_accounting k).2) _ ε hε
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : pos (k+1) ≤ pos k+4 := by
      change (if matchAt tm (pos k) then pos k + 4 else pos k + 1) ≤ _
      split_ifs <;> omega
    omega

end OMA.S_oeis_a286495
end

section
-- GapFrequencyBlocks
open Finset BigOperators

namespace OMA.S_oeis_a286495

/-- Position p survives the replacement iff none of the preceding three letters starts a match. -/
def visible (t : ℕ → ℕ) (p : ℕ) : Bool :=
  Bool.not (decide (1 ≤ p) && hit t (p-1)) &&
    Bool.not (decide (2 ≤ p) && hit t (p-2)) &&
    Bool.not (decide (3 ≤ p) && hit t (p-3))

def gapBit (t : ℕ → ℕ) (d p : ℕ) : ℕ :=
  if decide (0 < d) && visible t p && (output t p == 1) && gapOk t p d then 1 else 0

def sourceGapBit : ℕ → ℕ → ℕ := gapBit tm

def blockCount (x y d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 32, gapBit (localWord x y) d (i+4)

theorem sourceGapBit_le (d p : ℕ) : sourceGapBit d p ≤ 1 := by
  unfold sourceGapBit gapBit
  split <;> decide

theorem block_count (b d : ℕ) (hd : d ≤ 6) :
    (∑ i ∈ Finset.range 32, sourceGapBit d (32*b+(i+4))) = blockCount (tm b) (tm (b+1)) d := by
  unfold blockCount
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  let p := i+4
  change gapBit tm d (32*b+p) = gapBit (localWord (tm b) (tm (b+1))) d p
  have hv : visible tm (32*b+p) = visible (localWord (tm b) (tm (b+1))) p := by
    unfold visible
    simp only [show 32*b+p ≥ 1 by omega, show 32*b+p ≥ 2 by omega,
      show 32*b+p ≥ 3 by omega, show p ≥ 1 by omega, show p ≥ 2 by omega, show p ≥ 3 by omega,
      decide_true, Bool.true_and,
      show 32*b+p-1 = 32*b+(p-1) by omega,
      show 32*b+p-2 = 32*b+(p-2) by omega,
      show 32*b+p-3 = 32*b+(p-3) by omega,
      hit_local b (p-1) (by omega), hit_local b (p-2) (by omega), hit_local b (p-3) (by omega)]
  have hstep (e : ℕ) (he : e ≤ 6) :
      output tm (scan tm (32*b+p) e) =
        output (localWord (tm b) (tm (b+1))) (scan (localWord (tm b) (tm (b+1))) p e) := by
    rw [scan_local b p e (by omega)]
    exact output_local b _ (by have := scan_bound (localWord (tm b) (tm (b+1))) p e; omega)
  unfold gapBit gapOk
  rw [hv, output_local b p (by omega), hstep d hd]
  suffices h : (((List.range d).drop 1).all fun e => output tm (scan tm (32*b+p) e) != 1) =
      (((List.range d).drop 1).all fun e => output (localWord (tm b) (tm (b+1)))
        (scan (localWord (tm b) (tm (b+1))) p e) != 1) by rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro he
  have he' := List.mem_range.mp (List.mem_of_mem_drop he)
  rw [hstep e (by omega)]

private theorem pos_next (k : ℕ) : pos (k+1) = advance tm (pos k) := by
  simpa [scan] using pos_scan k 1

private theorem pos_step (k : ℕ) : pos k < pos (k+1) := by
  rw [pos_next]
  unfold advance
  split <;> omega

private theorem span (p : ℕ) : ∃ k, pos k ≤ p ∧ p < pos (k+1) := by
  induction p with
  | zero => exact ⟨0, by decide, pos_step 0⟩
  | succ p ih =>
    obtain ⟨k, h₁, h₂⟩ := ih
    by_cases h : p+1 < pos (k+1)
    · exact ⟨k, by omega, h⟩
    · exact ⟨k+1, by omega, by have := pos_step (k+1); omega⟩

private theorem even_no_hit (q : ℕ) : hit tm (2*q) = false := by
  apply Bool.eq_false_iff.mpr
  simp only [hit, ne_eq, decide_eq_true_eq]
  rintro ⟨_, _, h₂, h₃⟩
  rw [show 2*q+2 = 2*(q+1) by omega, tm_even] at h₂
  rw [show 2*q+3 = 2*(q+1)+1 by omega, tm_odd, h₂] at h₃
  contradiction

private theorem hit_near (p : ℕ) (h : hit tm p = true) :
    hit tm (p+1) = false ∧ hit tm (p+2) = false ∧ hit tm (p+3) = false := by
  have hh := h
  simp only [hit, decide_eq_true_eq] at hh
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hh
  refine ⟨?_, ?_, ?_⟩
  · simp [hit, h₁]
  · apply Bool.eq_false_iff.mpr
    simp only [hit, ne_eq, decide_eq_true_eq]
    rintro ⟨_, he, _⟩
    rw [show p+2+1 = p+3 by omega, h₃] at he
    contradiction
  · have ho : p % 2 = 1 := by
      by_contra hn
      rw [show p = 2*(p/2) by omega, even_no_hit] at h
      contradiction
    rw [show p+3 = 2*((p+3)/2) by omega, even_no_hit]

private theorem hit_on_pos (p : ℕ) (h : hit tm p = true) : ∃ k, pos k = p := by
  obtain ⟨k, hlo, hhi⟩ := span p
  refine ⟨k, ?_⟩
  by_contra hh
  rw [pos_next, advance] at hhi
  by_cases hb : hit tm (pos k) = true
  · simp [hb] at hhi
    obtain ⟨h₁,h₂,h₃⟩ := hit_near _ hb
    rcases (show p = pos k+1 ∨ p = pos k+2 ∨ p = pos k+3 by omega) with e|e|e <;> simp [e, h₁, h₂, h₃] at h
  · simp [show hit tm (pos k) = false by simpa using hb] at hhi
    omega

private theorem visible_of_pos (k : ℕ) : visible tm (pos k) = true := by
  have hmono : StrictMono pos := strictMono_nat_of_lt_succ pos_step
  have clear (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3) :
      Bool.not (decide (j ≤ pos k) && hit tm (pos k-j)) = true := by
    change Bool.not (decide (j ≤ pos k) && hit tm (pos k-j)) = true
    rw [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
    intro hp
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨r, hr⟩ := hit_on_pos _ hh
    have hrk : r < k := hmono.lt_iff_lt.mp (by omega)
    have hnext : pos (r+1) = pos r+4 := by simp [pos_next, advance, hr, hh]
    have hle := hmono.monotone (show r+1 ≤ k by omega)
    omega
  simp only [visible, clear 1 (by decide) (by decide), clear 2 (by decide) (by decide),
    clear 3 (by decide) (by decide), Bool.and_self]

theorem visible_iff_pos (p : ℕ) : visible tm p = true ↔ ∃ k, pos k = p := by
  constructor
  · intro hv
    obtain ⟨k, hlo, hhi⟩ := span p
    refine ⟨k, ?_⟩
    by_contra hh
    rw [pos_next, advance] at hhi
    by_cases hb : hit tm (pos k) = true
    · simp [hb] at hhi
      rcases (show p = pos k+1 ∨ p = pos k+2 ∨ p = pos k+3 by omega) with e|e|e
      · simp [visible, show p ≥ 1 by omega, show p-1 = pos k by omega, hb] at hv
      · simp [visible, show p ≥ 2 by omega, show p-2 = pos k by omega, hb] at hv
      · simp [visible, show p ≥ 3 by omega, show p-3 = pos k by omega, hb] at hv
    · simp [show hit tm (pos k) = false by simpa using hb] at hhi
      omega
  · rintro ⟨k, rfl⟩
    exact visible_of_pos k

theorem sourceGapBit_nonpos (d p : ℕ) (h : ¬ ∃ k, pos k = p) : sourceGapBit d p = 0 := by
  have hv : visible tm p = false := Bool.eq_false_iff.mpr (mt (visible_iff_pos p).mp h)
  simp [sourceGapBit, gapBit, hv]

theorem sourceGapBit_pos (d k : ℕ) :
    sourceGapBit d (pos k) =
      if decide (0 < d) && (w k == 1) && (w (k+d) == 1) &&
        ((List.range d).drop 1).all (fun e => w (k+e) != 1) then 1 else 0 := by
  simp [sourceGapBit, gapBit, visible_of_pos, output_w, gapOk, ← pos_scan, Bool.and_assoc]

def gapTable (x y d : ℕ) : ℕ :=
  (if x = y then [0,2,1,1,0,2,1]
    else if x = 0 then [0,3,1,2,0,1,2]
    else [0,3,2,1,0,1,1])[d]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem block_count_table (x y : Fin 2) (d : Fin 7) :
    blockCount x y d = gapTable x y d :=
  (by decide : ∀ (x y : Fin 2) (d : Fin 7), blockCount x y d = gapTable x y d) x y d

theorem blockCount_eq_table (x y d : ℕ) (hx : x < 2) (hy : y < 2) (hd : d ≤ 6) :
    blockCount x y d = gapTable x y d := block_count_table ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,by omega⟩


theorem sourceGapBit_pos_iff (d k : ℕ) :
    sourceGapBit d (pos k) = 1 ↔
      0 < d ∧ w k = 1 ∧ w (k+d) = 1 ∧ ∀ e, 0 < e → e < d → w (k+e) ≠ 1 := by
  rw [sourceGapBit_pos]
  have hmem (e : ℕ) : e ∈ (List.range d).drop 1 ↔ 0 < e ∧ e < d := by
    cases d with
    | zero => simp
    | succ d =>
      simp only [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨he, hd⟩; exact ⟨e-1, by omega, by omega⟩
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, bne_iff_ne, hmem]
  aesop

theorem sourceGapBit_forbidden (d p : ℕ) (hd : d ∉ ([1,2,3,5,6] : List ℕ)) :
    sourceGapBit d p = 0 := by
  by_cases hp : ∃ k, pos k = p
  · obtain ⟨k, rfl⟩ := hp
    have hbound := sourceGapBit_le d (pos k)
    by_contra h
    obtain ⟨hdpos, hw, hwd, hnone⟩ := (sourceGapBit_pos_iff d k).mp (by omega)
    obtain ⟨e, he, hwe, hnoe⟩ := next_gap k hw
    have hepos : 0 < e := by simp at he; omega
    have hde : d = e := by
      by_contra hde
      rcases lt_or_gt_of_ne hde with hh | hh
      · exact hnoe d hdpos hh hwd
      · exact hnone e hepos hh hwe
    exact hd (hde.symm ▸ he)
  · exact sourceGapBit_nonpos d p hp


end OMA.S_oeis_a286495
end

section
-- GeneralGapMethod
namespace OMA.S_oeis_a286495

open Filter Topology
open scoped BigOperators

/-- Weighted mean of a two-letter Thue–Morse table, with weights 1, 2, 2, 1. -/
noncomputable def pairMean (W : ℕ → ℕ → ℝ) : ℝ := (W 0 0 + 2*W 0 1 + 2*W 1 0 + W 1 1)/6

private lemma sum_cast_prefix (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k : ℝ)) = prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_range_succ, ih, prefixSum, Nat.cast_add]

private lemma shifted_prefix (f : ℕ → ℕ) (n : ℕ) :
    prefixSum (fun k => f (k+1)) n + f 0 = prefixSum f (n+1) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum] at *; omega

private lemma both_marginals (n : ℕ) :
    |2*(prefixSum tm n : ℝ)-n| ≤ 1 ∧
      |2*(prefixSum (fun k => tm (k+1)) n : ℝ)-n| ≤ 3 := by
  refine ⟨prefix_ones_error tm tm_even tm_odd tm_lt n, ?_⟩
  have ht := prefix_ones_error tm tm_even tm_odd tm_lt (n+1)
  have hshift : (prefixSum (fun k => tm (k+1)) n : ℝ) + tm 0 = prefixSum tm (n+1) := by
    exact_mod_cast shifted_prefix tm n
  have h₀ : (tm 0 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (tm_lt 0)
  have h₁ : 0 ≤ (tm 0 : ℝ) := Nat.cast_nonneg _
  push_cast at ht
  rw [abs_le] at ht ⊢
  constructor <;> linarith

/-- Any table of weights on adjacent binary letters of Thue–Morse has
sublinear prefix discrepancy relative to its exact weighted mean. -/
theorem pair_table_discrepancy (W : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |(∑ k ∈ Finset.range n, W (tm k) (tm (k+1))) - pairMean W*n| ≤ ε*n+C := by
  let B := (W 1 0 + W 1 1 - W 0 0 - W 0 1)/4
  let D := (W 0 1 + W 1 1 - W 0 0 - W 1 0)/4
  let E := (W 0 0 + W 1 1 - W 0 1 - W 1 0)/6
  have hpoint (k : ℕ) :
      W (tm k) (tm (k+1)) = pairMean W + B*(2*(tm k : ℝ)-1) +
        D*(2*(tm (k+1) : ℝ)-1) + E*(3*(eqPair tm k : ℝ)-1) := by
    have hk : tm k = 0 ∨ tm k = 1 := by have := tm_lt k; omega
    have hl : tm (k+1) = 0 ∨ tm (k+1) = 1 := by have := tm_lt (k+1); omega
    rcases hk with hk | hk <;> rcases hl with hl | hl <;>
      simp [pairMean, B, D, E, eqPair, hk, hl] <;> ring
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, W (tm k) (tm (k+1))) - pairMean W*n =
        B*(2*(prefixSum tm n : ℝ)-n) +
        D*(2*(prefixSum (fun k => tm (k+1)) n : ℝ)-n) + E*pairError tm n := by
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cast_prefix, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, pairError]
    ring
  let δ := ε / (|E|+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C, hC⟩ := pairError_sublinear tm tm_even tm_odd tm_lt δ hδ
  refine ⟨|B| + 3*|D| + |E| * C, fun n => ?_⟩
  have hd := both_marginals n
  have hle : |E| * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < |E| + 1)).mpr
    nlinarith
  rw [hsum]
  calc
    _ ≤ |B| * |2 * (prefixSum tm n : ℝ) - n| +
        |D| * |2 * (prefixSum (fun k => tm (k+1)) n : ℝ) - n| +
        |E| * |pairError tm n| := by
      simp only [← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |B| * 1 + |D| * 3 + |E| * (δ*n+C) := by gcongr; exact hd.1; exact hd.2; exact hC _
    _ ≤ ε*n + (|B| + 3*|D| + |E| * C) := by
      have hn := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
      nlinarith

/-- Convert sublinear discrepancy into a limit for normalized prefix totals. -/
theorem ratio_limit_of_discrepancy (F : ℕ → ℝ) (μ : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, |F n - μ*n| ≤ ε*n+C) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 μ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C/(ε/2)))
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := (lt_of_le_of_lt (le_max_left ..) hN).trans_le hnR
  have hsmall : C < (ε/2)*n := by
    have hc : C / (ε/2) < (n : ℝ) := (lt_of_le_of_lt (le_max_right ..) hN).trans_le hnR
    simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hc
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  rw [mul_comm (n : ℝ) μ]
  linarith [hC n]

/-- Limiting average of an arbitrary weighted Thue–Morse pair table. -/
theorem pair_table_limit (W : ℕ → ℕ → ℝ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, W (tm k) (tm (k+1))) / n)
      atTop (𝓝 (pairMean W)) :=
  ratio_limit_of_discrepancy _ _ (pair_table_discrepancy W)

/-- A bounded incomplete-block remainder does not affect the frequency obtained from
the two-block table. Here `F n` is the total score of the first `n` source sites,
and `W` scores each full block. The remainder bound can absorb a fixed initial offset. -/
theorem local_score_limit (F : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (B : ℕ) (hB : 0 < B)
    (R : ℝ) (hR : ∀ n : ℕ,
      |F n - ∑ k ∈ Finset.range (n/B), W (tm k) (tm (k+1))| ≤ R) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (pairMean W / B)) := by
  apply ratio_limit_of_discrepancy
  intro ε hε
  obtain ⟨C, hC⟩ := pair_table_discrepancy W ε hε
  refine ⟨R+C+|pairMean W / B| * B, fun n => ?_⟩
  let q := n/B
  let r := n % B
  let μ := pairMean W
  let T := ∑ k ∈ Finset.range q, W (tm k) (tm (k+1))
  have hNat : n = q*B+r := by
    dsimp [q, r]
    simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n B).symm
  have hn : (n : ℝ) = q*B+r := by exact_mod_cast hNat
  have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hrem : (r : ℝ) ≤ B := by exact_mod_cast (Nat.mod_lt n hB).le
  have hq : (q : ℝ) ≤ n := by exact_mod_cast (Nat.div_le_self n B)
  have hscale : (μ/(B : ℝ))*B = μ := div_mul_cancel₀ _ hBr.ne'
  have heq : μ*q - (μ/(B : ℝ))*n = -(μ/(B : ℝ))*r := by
    rw [hn, mul_add, ← mul_assoc, mul_right_comm (μ / (B : ℝ)), hscale]
    ring
  change |F n - (μ/(B : ℝ))*n| ≤ ε*n+(R+C+|μ/(B : ℝ)| * B)
  calc
    _ = |(F n - T) + (T - μ*q) + (μ*q - (μ/(B : ℝ))*n)| := by
      congr 1
      ring
    _ ≤ |F n - T| + |T - μ*q| + |μ*q - (μ/(B : ℝ))*n| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ R + (ε*q+C) + |μ/(B : ℝ)| * B := by
      have herr : |μ*q - (μ/(B : ℝ))*n| = |μ/(B : ℝ)| * r := by
        calc
          _ = |-(μ/(B : ℝ)) * (r : ℝ)| := congrArg abs heq
          _ = _ := by simp only [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r)]
      rw [herr]
      exact add_le_add (add_le_add (hR n) (hC q))
        (mul_le_mul_of_nonneg_left hrem (abs_nonneg _))
    _ ≤ ε*n+(R+C+|μ/(B : ℝ)| * B) := by linarith [mul_le_mul_of_nonneg_left hq hε.le]


end OMA.S_oeis_a286495
end

section
-- GapFrequencyRank
open Filter Topology
namespace OMA.S_oeis_a286495

private abbrev hitP (k : ℕ) := w k = 1
private theorem hitDensity : Tendsto (fun n : ℕ => (Nat.count hitP n : ℝ) / n)
    atTop (𝓝 (1/3)) := by
  apply density_of_discrepancy
  intro ε hε
  obtain ⟨C, hC⟩ := density_discrepancy ε hε
  exact ⟨C, fun n => by simpa [hitP, Nat.cast_mul, count_w_eq] using hC n⟩

theorem gapHitsInfinite : {k | w k = 1}.Infinite := A286495.infinite_of_density hitDensity

noncomputable abbrev hitRank := Nat.nth (fun k => w k = 1)
noncomputable def gapCutoff (n : ℕ) := pos (hitRank n)

theorem gapPosStrict : StrictMono pos := by
  apply strictMono_nat_of_lt_succ
  intro k
  change pos k < (if matchAt tm (pos k) then pos k+4 else pos k+1)
  split <;> omega

theorem gapCutoffStrict : StrictMono gapCutoff :=
  gapPosStrict.comp (Nat.nth_strictMono gapHitsInfinite)

theorem gapCutoff_top : Tendsto gapCutoff atTop atTop := gapCutoffStrict.tendsto_atTop

theorem gapCutoff_ratio : Tendsto (fun n => (gapCutoff n : ℝ)/n) atTop (𝓝 4) := by
  have htop := (Nat.nth_strictMono gapHitsInfinite).tendsto_atTop
  have hc := (hitDensity.comp htop).inv₀ (by norm_num : (1/3 : ℝ) ≠ 0)
  have hrank : Tendsto (fun n => (hitRank n : ℝ)/n) atTop (𝓝 3) := by
    simpa [Function.comp_def, hitRank, hitP, Nat.count_nth_of_infinite gapHitsInfinite] using hc
  have he (n : ℕ) : |(gapCutoff n : ℝ) - (2 * (hitRank n : ℝ) - 2*n)| ≤ 1 := by
    have ⟨h1,h2⟩ := scan_accounting (hitRank n)
    have hw : prefixSum w (hitRank n) = n := by
      rw [← count_w_eq]; exact Nat.count_nth_of_infinite gapHitsInfinite n
    rw [hw] at h2
    have hb := prefix_ones_error tm tm_even tm_odd tm_lt (gapCutoff n)
    change _ ≤ _ at hb
    unfold gapCutoff at *
    have h1r : (pos (hitRank n) : ℝ) = (hitRank n : ℝ) + 3*(prefixSum (matchBit tm) (pos (hitRank n)) : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) + 3*(prefixSum (matchBit tm) (pos (hitRank n)) : ℝ) = prefixSum tm (pos (hitRank n)) := by exact_mod_cast h2
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  have hbase : Tendsto (fun n => 2*((hitRank n : ℝ)/n)-2) atTop (𝓝 4) := by
    convert (tendsto_const_nhds (x := (2:ℝ)) |>.mul hrank |>.sub (tendsto_const_nhds (x := (2:ℝ)))) using 1 <;> norm_num
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbase.sub hz) (by simpa using hbase.add hz)
  all_goals
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh := abs_le.mp (he n)
    field_simp [hpos.ne'] <;> linarith

/-- Reindex an indicator under any strictly increasing embedding of the natural numbers. -/
theorem count_under_embedding (g : ℕ → ℕ) (hg : StrictMono g)
    (s : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hon : ∀ i, s (g i) = if P i then 1 else 0)
    (hoff : ∀ p, (¬ ∃ i, g i = p) → s p = 0) (n : ℕ) :
    prefixSum s (g n) = Nat.count P n := by
  have extend (a b : ℕ) (hab : a ≤ b) (hzero : ∀ p, a ≤ p → p < b → s p = 0) :
      prefixSum s b = prefixSum s a := by
    induction b with
    | zero => have := Nat.eq_zero_of_le_zero hab; subst a; rfl
    | succ b ih =>
      by_cases h : a ≤ b
      · rw [prefixSum, hzero b h (by omega), Nat.add_zero]
        exact ih h (fun p hp hpb => hzero p hp (by omega))
      · have : a = b+1 := by omega
        rw [this]
  induction n with
  | zero =>
    apply (extend 0 (g 0) (Nat.zero_le _) ?_).trans
    · rfl
    · intro p _ hp
      apply hoff
      rintro ⟨j,rfl⟩
      exact hp.not_ge (hg.monotone (Nat.zero_le j))
  | succ n ih =>
    rw [extend (g n+1) (g (n+1)) (hg (Nat.lt_succ_self n)) (by
      intro p hlo hhi
      apply hoff
      rintro ⟨j,rfl⟩
      have := hg.lt_iff_lt.mp hhi
      have := hg.lt_iff_lt.mp (show g n < g j by omega)
      omega), prefixSum, ih, Nat.count_succ, hon]

end OMA.S_oeis_a286495
end

section
-- GapFrequencyBridge
namespace OMA.S_oeis_a286495

private theorem drop_range_iff (d e : ℕ) : e ∈ (List.range d).drop 1 ↔ 0 < e ∧ e < d := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · rintro ⟨_,_⟩; exact ⟨e-1, by omega, by omega⟩

private theorem ranked_gap (i d : ℕ) (hd : 0 < d) :
    (w (hitRank i + d) = 1 ∧ ∀ e ∈ (List.range d).drop 1, w (hitRank i + e) ≠ 1) ↔
      a (i+2) - a (i+1) = d := by
  have hlt : hitRank i < hitRank (i+1) := Nat.nth_strictMono gapHitsInfinite (Nat.lt_succ_self _)
  have hnext : w (hitRank (i+1)) = 1 := Nat.nth_mem_of_infinite gapHitsInfinite _
  have clear (j : ℕ) (l : hitRank i < j) (r : j < hitRank (i+1)) : w j ≠ 1 :=
    fun h => l.not_ge (Nat.le_nth_of_lt_nth_succ r h)
  change _ ↔ (hitRank (i+1)+1) - (hitRank i +1) = d
  constructor
  · rintro ⟨hh,hs⟩
    rcases lt_trichotomy (hitRank i + d) (hitRank (i+1)) with h | h | h
    · exact (clear _ (by omega) h hh).elim
    · omega
    · have he := hs (hitRank (i+1)-hitRank i) ((drop_range_iff ..).mpr (by constructor <;> omega))
      exact (he (by simpa [show hitRank i + (hitRank (i+1)-hitRank i) = hitRank (i+1) by omega] using hnext)).elim
  · intro h
    refine ⟨by rwa [show hitRank i+d = hitRank (i+1) by omega], ?_⟩
    intro e he
    obtain ⟨_,_⟩ := (drop_range_iff ..).mp he
    exact clear _ (by omega) (by omega)

theorem gap_source_prefix (d n : ℕ) (hd : 0 < d) :
    prefixSum (sourceGapBit d) (gapCutoff n) =
      Nat.count (fun i => a (i+2) - a (i+1) = d) n := by
  apply count_under_embedding gapCutoff gapCutoffStrict
  · intro i
    unfold gapCutoff
    rw [sourceGapBit_pos]
    have hh : w (hitRank i) = 1 := Nat.nth_mem_of_infinite gapHitsInfinite _
    simp only [hd, decide_true, Bool.true_and, hh, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true, bne_iff_ne, ranked_gap i d hd]
  · intro p hp
    by_cases h : ∃ k, pos k = p
    · obtain ⟨k,rfl⟩ := h
      have hk : w k ≠ 1 := by
        intro hh
        exact hp ⟨Nat.count (fun u => w u = 1) k, congrArg pos (Nat.nth_count (p := fun u => w u = 1) hh)⟩
      simp [sourceGapBit_pos, hk]
    · exact sourceGapBit_nonpos d p h

end OMA.S_oeis_a286495
end

section
-- GapFrequencyLimit
open Filter Topology BigOperators

namespace OMA.S_oeis_a286495

theorem gap_limit_of_discrepancy (f : ℕ → ℝ) (L : ℝ)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, |f n - L * n| ≤ ε * n + C) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := hd (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C/(ε/2)))
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := (lt_of_le_of_lt (le_max_left ..) hN).trans_le hnR
  have hsmall : C < ε / 2 * n := by
    have hc : C / (ε/2) < (n : ℝ) := (lt_of_le_of_lt (le_max_right ..) hN).trans_le hnR
    linarith [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hc]
  rw [Real.dist_eq, ← mul_div_cancel_right₀ L hpos.ne', ← sub_div, abs_div,
    abs_of_pos hpos, div_lt_iff₀ hpos]
  linarith [hC n]

private lemma prefixSum_blocks (f : ℕ → ℕ) (n : ℕ) :
    prefixSum f (32*n+4) =
      prefixSum f 4 + ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range 32, f (32*k+(i+4)) := by
  have widen : ∀ m j : ℕ, prefixSum f (m+j) =
      prefixSum f m + ∑ i ∈ Finset.range j, f (m+i) := by
    intro m j
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, prefixSum, ih, Finset.sum_range_succ, Nat.add_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 32*(n+1)+4 = (32*n+4)+32 by omega, widen, ih, Nat.add_assoc]
    simp only [Nat.add_comm 4, Nat.add_assoc]

private lemma prefixSum_mono_diff (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (m j : ℕ) : prefixSum f m ≤ prefixSum f (m+j) ∧
      prefixSum f (m+j) ≤ prefixSum f m + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, prefixSum]
    have := hf (m+j)
    omega

/-- Extend a density on aligned blocks to arbitrary source-prefix lengths. -/
theorem extend_block_discrepancy (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (L : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
        |(∑ k ∈ Finset.range n, ∑ i ∈ Finset.range 32, (f (32*k+(i+4)) : ℝ)) -
          L*n| ≤ ε*n+C) :
    Tendsto (fun n => (prefixSum f n : ℝ) / n) atTop (𝓝 (L/32)) := by
  apply gap_limit_of_discrepancy
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  refine ⟨|C|+36+|L| * 36, ?_⟩
  intro n
  let q := (n-4)/32
  have hq : q ≤ n := by dsimp [q]; omega
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hbound : |(prefixSum f n : ℝ) - prefixSum f (32*q+4)| ≤ 31 := by
    rw [abs_le]
    by_cases hn : 32*q+4 ≤ n
    · have hh := prefixSum_mono_diff f hf (32*q+4) (n-(32*q+4))
      rw [Nat.add_sub_of_le hn] at hh
      have h1 : prefixSum f (32*q+4) ≤ prefixSum f n := hh.1
      have h2 : prefixSum f n ≤ prefixSum f (32*q+4) + 31 := by
        have : n-(32*q+4) ≤ 31 := by dsimp [q]; omega
        omega
      have h1R : (prefixSum f (32*q+4) : ℝ) ≤ prefixSum f n := by exact_mod_cast h1
      have h2R : (prefixSum f n : ℝ) ≤ prefixSum f (32*q+4) + 31 := by exact_mod_cast h2
      constructor <;> linarith
    · have hn' : n ≤ 32*q+4 := by omega
      have hh := prefixSum_mono_diff f hf n (32*q+4-n)
      rw [Nat.add_sub_of_le hn'] at hh
      have h1 : prefixSum f n ≤ prefixSum f (32*q+4) := hh.1
      have h2 : prefixSum f (32*q+4) ≤ prefixSum f n + 31 := by
        have : 32*q+4-n ≤ 31 := by dsimp [q]; omega
        omega
      have h1R : (prefixSum f n : ℝ) ≤ prefixSum f (32*q+4) := by exact_mod_cast h1
      have h2R : (prefixSum f (32*q+4) : ℝ) ≤ prefixSum f n + 31 := by exact_mod_cast h2
      constructor <;> linarith
  have hlinear : |L*q-L/32*n| ≤ |L| * 36 := by
    have hlow : 32*q ≤ n := by dsimp [q]; omega
    have hhi : n ≤ 32*q+36 := by dsimp [q]; omega
    have hlowR : 32*(q:ℝ) ≤ n := by exact_mod_cast hlow
    have hhiR : (n:ℝ) ≤ 32*(q:ℝ)+36 := by exact_mod_cast hhi
    rw [show L*(q:ℝ)-L/32*n = L*((q:ℝ)-n/32) by ring, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hinit : (prefixSum f 4 : ℝ) ≤ 4 := by
    exact_mod_cast (show prefixSum f 4 ≤ 4 from (prefixSum_mono_diff f hf 0 4).2)
  have heq : (prefixSum f (32*q+4) : ℝ) =
      prefixSum f 4 + ∑ k ∈ Finset.range q, ∑ i ∈ Finset.range 32, (f (32*k+(i+4)) : ℝ) := by
    exact_mod_cast prefixSum_blocks f q
  rw [show (prefixSum f n : ℝ)-L/32*n =
      (((prefixSum f n : ℝ)-prefixSum f (32*q+4)) +
        ((∑ k ∈ Finset.range q, ∑ i ∈ Finset.range 32, (f (32*k+(i+4)) : ℝ)) - L*q)) +
      ((L*q-L/32*n) + prefixSum f 4) by linarith]
  calc
    |(_ + _) + (_ + _)| ≤ (|_| + |_|) + (|_| + |_|) := by
      apply (abs_add_le _ _).trans
      exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ ε*n + (|C|+36+|L| * 36) := by
      linarith [hbound, hC q, hlinear, hinit, abs_of_nonneg (Nat.cast_nonneg (prefixSum f 4) : (0:ℝ) ≤ _),
        mul_le_mul_of_nonneg_left hqR hε.le, le_abs_self C]

end OMA.S_oeis_a286495
end

section
-- GapFrequencyExact
open Filter Topology BigOperators

namespace OMA.S_oeis_a286495

private def gapWeight (d x y : ℕ) : ℝ := gapTable x y d

private theorem gap_pair_mean (d : ℕ) (hd : 0 < d) (h6 : d ≤ 6) :
    pairMean (gapWeight d) = if d = 1 then 16/6 else if d = 4 then 0 else 8/6 := by
  interval_cases d <;> norm_num [pairMean, gapWeight, gapTable]

/-- Density of source positions that start a surviving one-to-one gap of size d. -/
theorem gap_source_density (d : ℕ) (h6 : d ≤ 6) :
    Tendsto (fun n : ℕ => (prefixSum (sourceGapBit d) n : ℝ) / n) atTop
      (𝓝 (pairMean (gapWeight d) / 32)) := by
  apply extend_block_discrepancy _ (sourceGapBit_le d)
  intro ε hε
  obtain ⟨C,hC⟩ := pair_table_discrepancy (gapWeight d) ε hε
  refine ⟨C, fun n => ?_⟩
  have hb (k : ℕ) : (∑ i ∈ Finset.range 32, (sourceGapBit d (32*k+(i+4)) : ℝ))
      = gapWeight d (tm k) (tm (k+1)) := by
    unfold gapWeight
    exact_mod_cast ((block_count k d h6).trans
      (blockCount_eq_table (tm k) (tm (k+1)) d (tm_lt _) (tm_lt _) h6))
  simp_rw [hb]
  exact hC n

/-- Frequencies among gaps between the first N+1 ones of the exact upstream word. -/
theorem exact_gap_frequency_bounded (d : ℕ) (hd : 0 < d) (h6 : d ≤ 6) :
    Tendsto (fun n : ℕ =>
      (Nat.count (fun i => a (i+2) - a (i+1) = d) n : ℝ) / n) atTop
        (𝓝 (if d = 1 then 1/3 else if d = 4 then 0 else 1/6)) := by
  have h := ((gap_source_density d h6).comp gapCutoff_top).mul gapCutoff_ratio
  have hmean : (pairMean (gapWeight d) / 32) * 4 =
      (if d = 1 then 1/3 else if d = 4 then 0 else (1/6 : ℝ)) := by
    rw [gap_pair_mean d hd h6]
    split_ifs <;> norm_num
  rw [hmean] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change (prefixSum (sourceGapBit d) (gapCutoff n) : ℝ) / gapCutoff n *
      (gapCutoff n / (n : ℝ)) = _
  rw [gap_source_prefix d n hd]
  have hne : (gapCutoff n : ℝ) ≠ 0 := by
    exact_mod_cast (show gapCutoff n ≠ 0 from
      Nat.ne_of_gt ((Nat.zero_le (gapCutoff 0)).trans_lt (gapCutoffStrict hn)))
  rw [div_mul_div_cancel₀ hne]




/-- The full limiting distribution, including zero mass at every other natural number. -/
theorem exact_gap_frequency (d : ℕ) :
    Tendsto (fun n : ℕ =>
      (Nat.count (fun i => a (i+2) - a (i+1) = d) n : ℝ) / n) atTop
        (𝓝 (if d = 1 then 1/3 else if d ∈ [2,3,5,6] then 1/6 else 0)) := by
  by_cases h : 0 < d ∧ d ≤ 6
  · have hf := exact_gap_frequency_bounded d h.1 h.2
    have h0 := h.1
    have h6 := h.2
    interval_cases d <;> simpa using hf
  · have hno (i : ℕ) : a (i+2) - a (i+1) ≠ d := by
      intro heq
      have hh := (assemble (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using density_discrepancy)).1
        (i+2) (by omega)
      rw [show i+2-1 = i+1 by omega, heq] at hh
      omega
    have hz (n : ℕ) : Nat.count (fun i => a (i+2) - a (i+1) = d) n = 0 :=
      Nat.count_of_forall_not (fun i _ => hno i)
    have hd1 : d ≠ 1 := by omega
    have hdrest : d ∉ ([2,3,5,6] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    simpa [hz, hd1, hdrest] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))


end OMA.S_oeis_a286495
end

section
-- LocalObservables
namespace OMA.S_oeis_a286495

open Filter Topology
open scoped BigOperators

/-- A local window has scores determined only by its actual letters. The table
constructs two consecutive Thue–Morse blocks, each copied or complemented as appropriate. -/
noncomputable def localScoreTable (m L : ℕ) (score : (Fin L → ℕ) → ℝ)
    (x y : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2^m), score (fun j =>
    if i + j.val < 2^m then (x + tm (i + j.val)) % 2
    else (y + tm (i + j.val - 2^m)) % 2)

private lemma twoBlocks (m b i : ℕ) (hi : i < 2^m + 2^m) :
    tm (2^m*b+i) = if i < 2^m then (tm b+tm i)%2
      else (tm (b+1)+tm (i-2^m))%2 := by
  split
  · exact tm_block m b i (by assumption)
  · rw [show 2^m*b+i = 2^m*(b+1)+(i-2^m) by rw [Nat.mul_succ]; omega]
    exact tm_block m (b+1) (i-2^m) (by omega)

/-- Every bounded finite-window statistic has an exact pair-table average.
Take the window length `L ≤ B = 2^m`. For a statistic with left context, start
each scored window at the left boundary of its context; the fixed initial
offset never changes a limiting average. -/
theorem finite_window_limit (m L : ℕ) (hL : L ≤ 2^m)
    (score : (Fin L → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hscore : ∀ i : ℕ, |score (fun j => tm (i+j.val))| ≤ M) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, score (fun j => tm (i+j.val))) / n)
      atTop (𝓝 (pairMean (localScoreTable m L score) / (2^m : ℕ))) := by
  let B : ℕ := 2^m
  let W := localScoreTable m L score
  let f (i : ℕ) := score (fun j => tm (i+j.val))
  let F (n : ℕ) := ∑ i ∈ Finset.range n, f i
  have hB : 0 < B := by dsimp [B]; positivity
  change Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (pairMean W / B))
  apply local_score_limit F W B hB (M * B)
  have single (b : ℕ) : (∑ i ∈ Finset.range B, f (B*b+i)) = W (tm b) (tm (b+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [f]
    congr 1
    funext j
    have hj := j.isLt
    rw [Nat.add_assoc]
    exact twoBlocks m b (i+j.val) (by change i+j.val < B+B; omega)
  have full (q : ℕ) : F (B*q) = ∑ b ∈ Finset.range q, W (tm b) (tm (b+1)) := by
    induction q with
    | zero => simp [F]
    | succ q ih =>
      rw [Finset.sum_range_succ, Nat.mul_succ]
      change (∑ i ∈ Finset.range (B*q+B), f i) = _
      rw [Finset.sum_range_add]
      change F (B*q) + (∑ i ∈ Finset.range B, f (B*q+i)) = _
      rw [ih, single]
  intro n
  rw [← full]
  let q := n/B
  let r := n%B
  change |F n - F (B*q)| ≤ M * (B : ℝ)
  have hsplit : n = B*q+r := by
    simpa [q, r, Nat.add_comm] using (Nat.mod_add_div n B).symm
  have hdiff : F n - F (B*q) = ∑ i ∈ Finset.range r, f (B*q+i) := by
    conv_lhs => rw [hsplit]
    simp only [F, Finset.sum_range_add, add_sub_cancel_left]
  rw [hdiff]
  calc
    _ ≤ ∑ i ∈ Finset.range r, |f (B*q+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range r, M := Finset.sum_le_sum (fun i _ => hscore _)
    _ = M*r := by simp [mul_comm]
    _ ≤ M*B := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.mod_lt n hB).le) hM


end OMA.S_oeis_a286495
end

namespace OMA.S_oeis_a286495
#print axioms exact_gap_frequency
#print axioms pair_table_limit
#print axioms finite_window_limit
end OMA.S_oeis_a286495

namespace OMA.S_oeis_a286495

private theorem window_bit (b i d : ℕ) (hi : i < 32) (hd : d ≤ 6) :
    sourceGapBit d (32*b+(i+4)) = gapBit (localWord (tm b) (tm (b+1))) d (i+4) := by
  let p := i+4
  change gapBit tm d (32*b+p) = gapBit (localWord (tm b) (tm (b+1))) d p
  have hv : visible tm (32*b+p) = visible (localWord (tm b) (tm (b+1))) p := by
    unfold visible
    simp only [show 32*b+p ≥ 1 by omega, show 32*b+p ≥ 2 by omega,
      show 32*b+p ≥ 3 by omega, show p ≥ 1 by omega, show p ≥ 2 by omega, show p ≥ 3 by omega,
      decide_true, Bool.true_and,
      show 32*b+p-1 = 32*b+(p-1) by omega,
      show 32*b+p-2 = 32*b+(p-2) by omega,
      show 32*b+p-3 = 32*b+(p-3) by omega,
      hit_local b (p-1) (by omega), hit_local b (p-2) (by omega), hit_local b (p-3) (by omega)]
  have hstep (e : ℕ) (he : e ≤ 6) :
      output tm (scan tm (32*b+p) e) =
        output (localWord (tm b) (tm (b+1))) (scan (localWord (tm b) (tm (b+1))) p e) := by
    rw [scan_local b p e (by omega)]
    exact output_local b _ (by have := scan_bound (localWord (tm b) (tm (b+1))) p e; omega)
  unfold gapBit gapOk
  rw [hv, output_local b p (by omega), hstep d hd]
  suffices h : (((List.range d).drop 1).all fun e => output tm (scan tm (32*b+p) e) != 1) =
      (((List.range d).drop 1).all fun e => output (localWord (tm b) (tm (b+1)))
        (scan (localWord (tm b) (tm (b+1))) p e) != 1) by rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro he
  have he' := List.mem_range.mp (List.mem_of_mem_drop he)
  rw [hstep e (by omega)]


private def windowPrefix (x y d r : ℕ) :=
  prefixSum (fun i => gapBit (localWord x y) d (i+4)) r

private abbrev balanced (u v : ℕ) := v ≤ u ∧ u ≤ v+1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem window_balanced (x y : Fin 2) (r : Fin 33) :
    balanced (windowPrefix x y 3 r) (windowPrefix x y 6 r) :=
  (by decide : ∀ (x y : Fin 2) (r : Fin 33),
    balanced (windowPrefix x y 3 r) (windowPrefix x y 6 r)) x y r

private theorem window_end (x y : Fin 2) :
    windowPrefix x y 3 32 = windowPrefix x y 6 32 :=
  (by decide : ∀ (x y : Fin 2), windowPrefix x y 3 32 = windowPrefix x y 6 32) x y

private theorem slice (b r d : ℕ) (hr : r ≤ 32) (hd : d ≤ 6) :
    prefixSum (sourceGapBit d) (32*b+4+r) =
      prefixSum (sourceGapBit d) (32*b+4) + windowPrefix (tm b) (tm (b+1)) d r := by
  induction r with
  | zero => simp [windowPrefix,prefixSum]
  | succ r ih =>
    rw [show 32*b+4+(r+1) = (32*b+4+r)+1 by omega, prefixSum, ih (by omega)]
    rw [show 32*b+4+r = 32*b+(r+4) by omega, window_bit b r d (by omega) hd]
    simp [windowPrefix,prefixSum,Nat.add_assoc]

private theorem balance_at_boundary (b : ℕ) :
    prefixSum (sourceGapBit 3) (32*b+4) = prefixSum (sourceGapBit 6) (32*b+4) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 32*(b+1)+4 = 32*b+4+32 by omega, slice b 32 3 (by decide) (by decide),
      slice b 32 6 (by decide) (by decide), ih]
    exact congrArg _ (window_end ⟨tm b,tm_lt _⟩ ⟨tm (b+1),tm_lt _⟩)

private theorem source_balanced (n : ℕ) :
    balanced (prefixSum (sourceGapBit 3) n) (prefixSum (sourceGapBit 6) n) := by
  by_cases h : n < 4
  · exact (by decide : ∀ j : Fin 4, balanced (prefixSum (sourceGapBit 3) j)
       (prefixSum (sourceGapBit 6) j)) ⟨n,h⟩
  · let b := (n-4)/32
    let r := (n-4)%32
    have hr : r < 32 := Nat.mod_lt _ (by decide)
    have e : n = 32*b+4+r := by dsimp [b,r]; omega
    rw [e,slice b r 3 (by omega) (by decide),slice b r 6 (by omega) (by decide),balance_at_boundary b]
    have w := window_balanced ⟨tm b,tm_lt _⟩ ⟨tm (b+1),tm_lt _⟩ ⟨r,by omega⟩
    change balanced (windowPrefix (tm b) (tm (b+1)) 3 r) (windowPrefix (tm b) (tm (b+1)) 6 r) at w
    unfold balanced at w
    unfold balanced
    omega

/-- Among every initial segment of gaps, there are as many 3s as 6s, or one extra 3.
Consequently the subsequence obtained by retaining only 3s and 6s alternates. -/
theorem gap_three_six_interlace (n : ℕ) :
    let countGap := fun d => Nat.count (fun i => a (i+2) - a (i+1) = d) n
    countGap 6 ≤ countGap 3 ∧ countGap 3 ≤ countGap 6 + 1 := by
  simpa only [balanced,gap_source_prefix 3 n (by decide),gap_source_prefix 6 n (by decide)]
    using source_balanced (gapCutoff n)

#print axioms gap_three_six_interlace
end OMA.S_oeis_a286495

section
open Finset BigOperators

namespace OMA.S_oeis_a286495

def pairDeviation (n : ℕ) : ℤ := 3 * (prefixSum (eqPair tm) n : ℤ) - n

private lemma pairBound (n : ℕ) : prefixSum (eqPair tm) n ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [prefixSum]
    have h : eqPair tm n ≤ 1 := by unfold eqPair; split <;> decide
    omega

lemma pairDeviation_even (n : ℕ) : pairDeviation (2*n) = -pairDeviation n := by
  have h := prefix_eqPair_even tm tm_even tm_odd tm_lt n
  have hB := pairBound n
  unfold pairDeviation
  omega

lemma pairDeviation_odd (n : ℕ) : pairDeviation (2*n+1) = -pairDeviation n - 1 := by
  have h := prefix_eqPair_odd tm tm_even tm_odd tm_lt n
  have hB := pairBound n
  unfold pairDeviation
  omega

/-- A base-four digit contributes its high bit minus its low bit. -/
lemma pairDeviation_base4 (n r : ℕ) (hr : r < 4) :
    pairDeviation (4*n+r) = pairDeviation n + (r/2 : ℕ) - (r%2 : ℕ) := by
  interval_cases r
  · rw [show 4*n+0 = 2*(2*n) by omega, pairDeviation_even, pairDeviation_even]
    omega
  · rw [show 4*n+1 = 2*(2*n)+1 by omega, pairDeviation_odd, pairDeviation_even]
    omega
  · rw [show 4*n+2 = 2*(2*n+1) by omega, pairDeviation_even, pairDeviation_odd]
    omega
  · rw [show 4*n+3 = 2*(2*n+1)+1 by omega, pairDeviation_odd, pairDeviation_odd]
    omega

lemma pairDeviation_quaternary (k n : ℕ) (hn : n < 4^k) : |pairDeviation n| ≤ k := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := by omega
    subst n
    decide
  | succ k ih =>
    have h : n/4 < 4^k := by rw [pow_succ] at hn; omega
    have hb := abs_le.mp (ih (n/4) h)
    have hs : n = 4*(n/4) + n%4 := by omega
    have hr : pairDeviation n = pairDeviation (n/4) + ((n%4)/2 : ℕ) - ((n%4)%2 : ℕ) := by
      conv_lhs => rw [hs]
      exact pairDeviation_base4 _ _ (by omega)
    rw [hr, abs_le]
    omega

def alternatingIndex : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * alternatingIndex k + 1

lemma alternatingIndex_formula (k : ℕ) : 3*alternatingIndex k+1 = 4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [alternatingIndex, pow_succ]; omega

lemma alternatingIndex_pairDeviation (k : ℕ) : pairDeviation (alternatingIndex k) = -(k : ℤ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [alternatingIndex, show 4*alternatingIndex k+1 = 2*(2*alternatingIndex k)+1 by omega,
      pairDeviation_odd, pairDeviation_even, ih]
    omega

lemma alternatingIndex_tm (k : ℕ) : tm (alternatingIndex k) = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [alternatingIndex, show 4*alternatingIndex k+1 = 2*(2*alternatingIndex k)+1 by omega,
      tm_odd, tm_even, ih]
    omega

def blockDeviation (x y : ℕ) : ℤ :=
  3 * (gapTable x y 1 : ℤ) - (gapTable x y 1 + gapTable x y 2 +
    gapTable x y 3 + gapTable x y 5 + gapTable x y 6 : ℕ)

private lemma blockDev_identity (x y : ℕ) (hx : x < 2) (hy : y < 2) :
    2 * blockDeviation x y = 1 - 3*(if x = y then (1 : ℤ) else 0) + (x : ℤ) - y := by
  interval_cases x <;> interval_cases y <;> decide

def blockPrefixDeviation (n : ℕ) : ℤ :=
  ∑ i ∈ range n, blockDeviation (tm i) (tm (i+1))

theorem blockPrefixDeviation_formula (n : ℕ) :
    2 * blockPrefixDeviation n = -pairDeviation n - (tm n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ht := blockDev_identity (tm n) (tm (n+1)) (tm_lt _) (tm_lt _)
    have hdev : pairDeviation (n+1) = pairDeviation n + 3*(eqPair tm n : ℤ)-1 := by
      simp only [pairDeviation, prefixSum]
      omega
    rw [blockPrefixDeviation, sum_range_succ, hdev]
    change 2 * (blockPrefixDeviation n + _) = _
    have hc : (eqPair tm n : ℤ) = if tm n = tm (n+1) then 1 else 0 := by
      unfold eqPair
      split <;> rfl
    rw [← hc] at ht
    omega

theorem blockPrefixDeviation_alternating (k : ℕ) :
    blockPrefixDeviation (alternatingIndex k) = (k / 2 : ℕ) := by
  have h := blockPrefixDeviation_formula (alternatingIndex k)
  rw [alternatingIndex_pairDeviation, alternatingIndex_tm] at h
  omega

theorem blockPrefixDeviation_quaternary (k n : ℕ) (hn : n < 4^k) :
    2 * |blockPrefixDeviation n| ≤ (k : ℤ) + 1 := by
  have h := blockPrefixDeviation_formula n
  have hb := abs_le.mp (pairDeviation_quaternary k n hn)
  have ht := tm_lt n
  rcases le_total 0 (blockPrefixDeviation n) with hp | hp
  · rw [abs_of_nonneg hp]
    omega
  · rw [abs_of_nonpos hp]
    omega

end OMA.S_oeis_a286495
end


section
open Finset BigOperators Filter

namespace OMA.S_oeis_a286495

def gapScore (p : ℕ) : ℤ :=
  3 * (sourceGapBit 1 p : ℤ) - (sourceGapBit 1 p + sourceGapBit 2 p +
    sourceGapBit 3 p + sourceGapBit 5 p + sourceGapBit 6 p : ℕ)

def sourceDeviation (p : ℕ) : ℤ := ∑ i ∈ range p, gapScore i

private theorem score_bound (p : ℕ) : |gapScore p| ≤ 4 := by
  have h1 := sourceGapBit_le 1 p
  have h2 := sourceGapBit_le 2 p
  have h3 := sourceGapBit_le 3 p
  have h5 := sourceGapBit_le 5 p
  have h6 := sourceGapBit_le 6 p
  unfold gapScore
  rw [abs_le]
  omega

private theorem score_block (b : ℕ) :
    (∑ i ∈ range 32, gapScore (32*b+(i+4))) = blockDeviation (tm b) (tm (b+1)) := by
  have counts (d : ℕ) (hd : d ≤ 6) :
      (∑ i ∈ range 32, (sourceGapBit d (32*b+(i+4)) : ℤ)) =
        gapTable (tm b) (tm (b+1)) d := by
    exact_mod_cast (block_count b d hd).trans
      (blockCount_eq_table _ _ d (tm_lt _) (tm_lt _) hd)
  simp only [gapScore, blockDeviation, Nat.cast_add, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [counts 1 (by decide), counts 2 (by decide), counts 3 (by decide),
    counts 5 (by decide), counts 6 (by decide)]

theorem sourceDeviation_blocks (b : ℕ) :
    sourceDeviation (32*b+4) = sourceDeviation 4 + blockPrefixDeviation b := by
  induction b with
  | zero => simp [blockPrefixDeviation]
  | succ b ih =>
    rw [show 32*(b+1)+4 = (32*b+4)+32 by omega]
    unfold sourceDeviation
    rw [sum_range_add]
    change sourceDeviation (32*b+4) + _ = sourceDeviation 4 + _
    simp_rw [show ∀ i : ℕ, 32*b+4+i = 32*b+(i+4) by intro; omega]
    rw [score_block, ih]
    simp only [blockPrefixDeviation, sum_range_succ, add_assoc]

lemma gapScore_off (p : ℕ) (hp : ¬ ∃ i, gapCutoff i = p) :
    gapScore p = 0 := by
  have hz (d : ℕ) : sourceGapBit d p = 0 := by
    by_cases h : ∃ k, pos k = p
    · obtain ⟨k,rfl⟩ := h
      have hk : w k ≠ 1 := by
        intro hh
        exact hp ⟨Nat.count (fun u => w u = 1) k, congrArg pos
          (Nat.nth_count (p := fun u => w u = 1) hh)⟩
      simp [sourceGapBit_pos, hk]
    · exact sourceGapBit_nonpos d p h
  simp [gapScore, hz]

private lemma sum_of_prefix (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, prefixSum, ih]

private noncomputable def actualGap (i : ℕ) := a (i+2) - a (i+1)
noncomputable def gapDeviation (n : ℕ) : ℤ := 3*(Nat.count (fun i => actualGap i = 1) n : ℤ)-n

private lemma actualGap_mem (i : ℕ) : actualGap i ∈ [1,2,3,5,6] := by
  have h := (assemble (by
    intro ε h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using density_discrepancy ε h)).1 (i+2) (by omega)
  simpa [actualGap] using h

private lemma gapCount_all (n : ℕ) :
    Nat.count (fun i => actualGap i = 1) n + Nat.count (fun i => actualGap i = 2) n +
    Nat.count (fun i => actualGap i = 3) n + Nat.count (fun i => actualGap i = 5) n +
    Nat.count (fun i => actualGap i = 6) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := actualGap_mem n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [Nat.count_succ]
    rcases h with h | h | h | h | h <;> simp [h] <;> omega

theorem sourceDeviation_cutoff (n : ℕ) : sourceDeviation (gapCutoff n) = gapDeviation n := by
  unfold sourceDeviation gapScore gapDeviation
  simp only [Nat.cast_add, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hcount (d : ℕ) (hd : 0 < d) :
      (∑ i ∈ range (gapCutoff n), (sourceGapBit d i : ℤ)) =
        (Nat.count (fun i => a (i+2) - a (i+1) = d) n : ℤ) := by
    exact_mod_cast (sum_of_prefix (sourceGapBit d) (gapCutoff n)).trans (gap_source_prefix d n hd)
  rw [hcount 1 (by decide), hcount 2 (by decide), hcount 3 (by decide),
    hcount 5 (by decide), hcount 6 (by decide)]
  have h := congrArg (fun x : ℕ => (x : ℤ)) (gapCount_all n)
  unfold actualGap at h ⊢
  push_cast at h
  omega

/-- Each source prefix contains exactly the first n gap starts, for some n. -/
theorem sourceDeviation_is_gapDeviation (p : ℕ) : ∃ n ≤ p, sourceDeviation p = gapDeviation n := by
  classical
  have hex : ∃ n, p ≤ gapCutoff n := ⟨p, gapCutoffStrict.id_le p⟩
  let n := Nat.find hex
  have hn : p ≤ gapCutoff n := Nat.find_spec hex
  have hn' : n ≤ p := Nat.find_min' hex (gapCutoffStrict.id_le p)
  refine ⟨n, hn', ?_⟩
  rw [← sourceDeviation_cutoff]
  have he : (∑ i ∈ range (gapCutoff n-p), gapScore (p+i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply gapScore_off
    rintro ⟨j,hj⟩
    have hjn : j < n := gapCutoffStrict.lt_iff_lt.mp (by have := mem_range.mp hi; omega)
    exact (Nat.find_min hex hjn) (by omega)
  unfold sourceDeviation
  conv_rhs => rw [show gapCutoff n = p + (gapCutoff n-p) by omega, sum_range_add, he, add_zero]

private lemma sourceDeviation_move (p j : ℕ) :
    |sourceDeviation (p+j) - sourceDeviation p| ≤ 4*(j : ℤ) := by
  unfold sourceDeviation
  rw [sum_range_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range j, |gapScore (p+i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range j, (4 : ℤ) := sum_le_sum (fun _ _ => score_bound _)
    _ = _ := by simp [mul_comm]

theorem sourceDeviation_quaternary (k p : ℕ) (hp : p < 32*4^k+4) :
    2*|sourceDeviation p| ≤ (k : ℤ)+281 := by
  by_cases h : p < 4
  · have hbound := sourceDeviation_move 0 p
    rw [zero_add, show sourceDeviation 0 = 0 by rfl, sub_zero] at hbound
    omega
  · let b := (p-4)/32
    let r := (p-4)%32
    have hs : p = (32*b+4)+r := by dsimp [b,r]; omega
    have hb : b < 4^k := by dsimp [b]; omega
    have hr : r < 32 := by dsimp [r]; omega
    have hm := abs_le.mp (sourceDeviation_move (32*b+4) r)
    have h4 := sourceDeviation_move 0 4
    simp only [zero_add, sourceDeviation, range_zero, sum_empty, sub_zero] at h4
    change |sourceDeviation 4| ≤ 4 * (4 : ℤ) at h4
    have h4' := abs_le.mp h4
    rw [← hs, sourceDeviation_blocks] at hm
    have hc := blockPrefixDeviation_quaternary k b hb
    have hc' := abs_le.mp (show |blockPrefixDeviation b| ≤ (k+1 : ℤ) / 2 by omega)
    rcases le_total 0 (sourceDeviation p) with hz | hz
    · rw [abs_of_nonneg hz]; omega
    · rw [abs_of_nonpos hz]; omega

set_option maxRecDepth 10000 in
theorem sourceDeviation_initial : sourceDeviation 4 = 1 := by decide
theorem gapDeviation_unboundedAbove : ∀ M : ℤ, ∃ n : ℕ, M ≤ gapDeviation n := by
  intro M
  let k := 2 * (M-sourceDeviation 4).toNat
  obtain ⟨n,_,hn⟩ := sourceDeviation_is_gapDeviation (32*alternatingIndex k+4)
  rw [sourceDeviation_blocks, blockPrefixDeviation_alternating] at hn
  refine ⟨n,?_⟩
  dsimp [k] at hn
  omega

/-- Logarithmic error in the actual number of consecutive gaps. -/
theorem gapDeviation_quaternary :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, n < 4^k →
      2*|gapDeviation n| ≤ (k : ℤ) + 281 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp gapCutoff_ratio 1 (by norm_num)
  refine ⟨max N 1, fun n hn k hk => ?_⟩
  have hp := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, abs_lt] at hp
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by have := le_trans (le_max_right N 1) hn; omega)
  have hlt : (gapCutoff n : ℝ) < 5 * n := by
    apply (div_lt_iff₀ hpos).mp
    linarith [hp.2]
  have hn' : gapCutoff n < 5*n := by exact_mod_cast hlt
  rw [← sourceDeviation_cutoff]
  apply sourceDeviation_quaternary
  omega

/-- For both signs, specific source blocks force deviation proportional to the bit length.
The two witnessing gap prefixes have at most exponentially many gaps. -/
theorem gapDeviation_opposite_witnesses (k : ℕ) :
    (∃ n ≤ 32*alternatingIndex k+4,
      gapDeviation n = sourceDeviation 4 + (k/2 : ℕ)) ∧
    (∃ n ≤ 64*alternatingIndex k+4,
      gapDeviation n = sourceDeviation 4 - ((k+1)/2 : ℕ)) := by
  constructor
  · obtain ⟨n, hn, he⟩ := sourceDeviation_is_gapDeviation (32*alternatingIndex k+4)
    rw [sourceDeviation_blocks, blockPrefixDeviation_alternating] at he
    exact ⟨n, hn, he.symm⟩
  · obtain ⟨n, hn, he⟩ := sourceDeviation_is_gapDeviation (32*(2*alternatingIndex k)+4)
    have ht := blockPrefixDeviation_formula (2*alternatingIndex k)
    rw [pairDeviation_even, alternatingIndex_pairDeviation, tm_even, alternatingIndex_tm] at ht
    rw [sourceDeviation_blocks] at he
    refine ⟨n, by omega, ?_⟩
    omega

/-- Explicit logarithmic witnesses, including the contribution of the initial four positions. -/
theorem gapDeviation_opposite_witnesses_exact (k : ℕ) :
    (∃ n ≤ 32*alternatingIndex k+4, gapDeviation n = 1 + (k/2 : ℕ)) ∧
    (∃ n ≤ 64*alternatingIndex k+4, gapDeviation n = 1 - ((k+1)/2 : ℕ)) := by
  simpa only [sourceDeviation_initial] using gapDeviation_opposite_witnesses k

#print axioms gapDeviation_quaternary
#print axioms gapDeviation_opposite_witnesses_exact
#print axioms sourceDeviation_is_gapDeviation

#print axioms gapDeviation_unboundedAbove
#print axioms sourceDeviation_quaternary

end OMA.S_oeis_a286495
end


section
namespace OMA.S_oeis_a286495

/-- Both signs reach the leading coefficient one half on the scale 4^k,
within absolute additive constants. -/
theorem gapDeviation_quaternary_sharp (k : ℕ) (hk : 3 ≤ k) :
    (∃ n < 4^k, (k : ℤ) - 4 ≤ 2 * gapDeviation n) ∧
    (∃ n < 4^k, 2 * gapDeviation n ≤ 5 - (k : ℤ)) := by
  let j := k-3
  have hj : j+3 = k := by dsimp [j]; omega
  have hpow : 4^k = 64 * 4^j := by
    rw [← hj, pow_add]
    ring
  have hidx := alternatingIndex_formula j
  have hsize : 64 * alternatingIndex j + 4 < 4^k := by
    rw [hpow]
    omega
  obtain ⟨⟨n,hn,hpos⟩,⟨m,hm,hneg⟩⟩ := gapDeviation_opposite_witnesses_exact j
  refine ⟨⟨n, by omega, by omega⟩, ⟨m, by omega, by omega⟩⟩

#print axioms gapDeviation_quaternary_sharp

end OMA.S_oeis_a286495
end
