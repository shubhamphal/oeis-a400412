module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace OeisA400412

/-- Number of positive odd divisors of `v`. -/
def oddDivisorCount (v : ℕ) : ℕ :=
  (v.divisors.filter Odd).card

/-- Recursive count of maximal `2`-dense contiguous blocks of a sorted list of positive integers:
an adjacent step from `a` to `b` remains in the same block when `b ≤ 2 * a` and starts a new block
when `2 * a < b`. -/
def countTwoDenseBlocks : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest =>
      (if 2 * a < b then 1 else 0) + countTwoDenseBlocks (b :: rest)

/-- Number of maximal `2`-dense sublists of the sorted positive divisors of `v` (OEIS A237271). -/
def twoDenseBlocks (v : ℕ) : ℕ :=
  countTwoDenseBlocks (v.divisors.sort (· ≤ ·))

/-- The triangle of OEIS A400412: the least positive integer `v` with `n` odd divisors and `k`
maximal `2`-dense divisor blocks, or `0` if no such integer exists. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {v : ℕ | 0 < v ∧ oddDivisorCount v = n ∧ twoDenseBlocks v = k}

/-- Least odd positive integer `v` with `n` odd divisors and `k` maximal `2`-dense divisor blocks,
or `0` if no such odd integer exists. -/
noncomputable def oddT (n k : ℕ) : ℕ :=
  sInf {v : ℕ | Odd v ∧ oddDivisorCount v = n ∧ twoDenseBlocks v = k}

/-- Least odd positive integer with exactly `n` positive divisors (OEIS A038547). -/
noncomputable def minOddWithDivisors (n : ℕ) : ℕ :=
  sInf {m : ℕ | Odd m ∧ m.divisors.card = n}

/-- Upper-half step bound `⌊(√(8v + 1) - 1) / 2⌋` of the symmetric representation of `σ(v)`
(OEIS A003056), the largest `r` satisfying `r * (r + 1) ≤ 2 * v`. -/
def srsRowBound (v : ℕ) : ℕ :=
  (Nat.sqrt (8 * v + 1) - 1) / 2

/-- Signed alternating step of OEIS A237048 at leg index `i`: `+1` at odd divisors of `v`, `-1` at
even divisors `i` of `2 * v` with `2 * v / i` odd, and `0` otherwise. -/
def srsStep (v i : ℕ) : ℤ :=
  if Odd i then
    if i ∣ v then 1 else 0
  else
    if i ∣ 2 * v ∧ Odd (2 * v / i) then -1 else 0

/-- Diagonal width of the upper half of Pol's symmetric representation `SRS(v)` at index `j`
(OEIS A249223). -/
def srsWidth (v j : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 j, srsStep v i

/-- Auxiliary state-tracked counter of maximal contiguous positive runs in a list of integers. -/
def countPosRunsAux : Bool → List ℤ → ℕ
  | _, [] => 0
  | false, x :: xs =>
      if 0 < x then 1 + countPosRunsAux true xs else countPosRunsAux false xs
  | true, x :: xs =>
      if 0 < x then countPosRunsAux true xs else countPosRunsAux false xs

/-- Number of maximal contiguous positive runs in a symmetric width profile. -/
def countPosRuns (xs : List ℤ) : ℕ :=
  countPosRunsAux false xs

/-- Number of parts of Pol's symmetric representation `SRS(v)` of `σ(v)` (OEIS A237271), counted
as maximal contiguous positive runs of the full symmetric diagonal-width profile. -/
def srsParts (v : ℕ) : ℕ :=
  let half := (List.range (srsRowBound v)).map (fun idx => srsWidth v (idx + 1))
  countPosRuns (half ++ half.reverse)


/-- Self-contained equivalence between Pol's symmetric-representation part count `srsParts v`
(OEIS A237271) and Hoft's maximal `2`-dense divisor-block count `twoDenseBlocks v`. -/
theorem srsParts_eq_twoDenseBlocks (v : ℕ) (hv : 1 ≤ v) :
    srsParts v = twoDenseBlocks v := by
  sorry

/-- Equivalence of the two definitions of `T(n, k)` in OEIS A400412: minimizing over positive
integers with `n` odd divisors and `k` maximal `2`-dense divisor blocks coincides identically with
minimizing over positive integers with `n` odd divisors and `k` parts in `SRS(v)`. -/
theorem T_eq_srs_sInf (n k : ℕ) :
    T n k = sInf {v : ℕ | 0 < v ∧ oddDivisorCount v = n ∧ srsParts v = k} := by
  sorry

/-- Domain vanishing (`k > n` and odd `n` with even `k`) and exact evaluation of all prime rows of
`T(n, k)`. -/
theorem vanishing_and_prime_rows :
    (∀ n k : ℕ, n < k → T n k = 0) ∧
    (∀ n k : ℕ, Odd n → Even k → T n k = 0) ∧
    (∀ p : ℕ, p.Prime →
      T p 1 = 2 * 3 ^ (p - 1) ∧ T p p = 3 ^ (p - 1) ∧
        ∀ k : ℕ, 1 < k → k < p → T p k = 0) := by
  sorry

/-- Complete closed form and parity of columns `k = 1` and `k = 2`: `T(1, 1) = 1`,
`T(n, 1) = 2 * minOddWithDivisors n` (positive and even, matching OEIS A398694 = `2 * A038547`) for
all `n ≥ 2`, `T(2, 2) = 3`, and `T(n, 2)` is positive and even for every even `n ≥ 4` (and `0` for
all odd `n`). -/
theorem col1_and_col2_classification :
    T 1 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → T n 1 = 2 * minOddWithDivisors n ∧ 0 < T n 1 ∧ Even (T n 1)) ∧
    T 2 2 = 3 ∧
    (∀ n : ℕ, 4 ≤ n → Even n → 0 < T n 2 ∧ Even (T n 2)) := by
  sorry

/-- Exact evaluation of the unique column-3 exception at row `n = 8`: `minOddWithDivisors 8 = 105`,
`twoDenseBlocks 105 = 4`, and `T 8 3 = 135` (`= 3^3 * 5`, odd). -/
theorem row8_col3_eq :
    T 8 3 = 135 ∧ minOddWithDivisors 8 = 105 ∧ twoDenseBlocks 105 = 4 := by
  sorry

/-- Complete characterization, universal oddness (Conjecture (1) at `k = 3`), and exact closed form
of column `k = 3` of OEIS A400412 for every `n ≥ 1`. -/
theorem col3_classification_and_odd (n : ℕ) (hn : 1 ≤ n) :
    (0 < T n 3 ↔ n = 3 ∨ (4 ≤ n ∧ ¬ n.Prime)) ∧
    (0 < T n 3 → Odd (T n 3)) ∧
    (0 < T n 3 → n ≠ 8 → T n 3 = minOddWithDivisors n) := by
  sorry

/-- Unconditional resolution of Hoft's column non-monotonicity observation (OEIS A400412): for
every column `k ≥ 1`, the sequence of positive values `T(n, k)` contains both infinitely many strict
inversions (`N ≤ n₁ < n₂` with `0 < T n₂ k < T n₁ k`) and infinitely many strict ascents
(`N ≤ m₁ < m₂` with `0 < T m₁ k < T m₂ k`). -/
theorem column_infinitely_nonmonotone (k N : ℕ) (hk : 1 ≤ k) :
    (∃ n₁ n₂ : ℕ, N ≤ n₁ ∧ n₁ < n₂ ∧ 0 < T n₂ k ∧ T n₂ k < T n₁ k) ∧
    (∃ m₁ m₂ : ℕ, N ≤ m₁ ∧ m₁ < m₂ ∧ 0 < T m₁ k ∧ T m₁ k < T m₂ k) := by
  sorry

/-- Unconditional proof of Hoft's Conjecture (2) on OEIS A400412: `T(2 * p, k) = 0` for every prime
`p` and every even `k` with `4 ≤ k < p`, including the open value `T(10, 4) = 0`. -/
theorem hoft_conjecture_two :
    (∀ p k : ℕ, p.Prime → Even k → 4 ≤ k → k < p → T (2 * p) k = 0) ∧
    T 10 4 = 0 := by
  sorry

/-- Complete characterization of the positive support of row `2 * p` and unconditional proof of
Hoft's Conjecture (1) on row `2 * p` for every prime `p` and every `1 ≤ k ≤ 2 * p`. -/
theorem twice_prime_support_and_odd (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hk2p : k ≤ 2 * p) :
    (0 < T (2 * p) k ↔ k = 1 ∨ k = 2 ∨ (Odd k ∧ k < p) ∨ p ≤ k) ∧
    (3 ≤ k → 0 < T (2 * p) k → Odd (T (2 * p) k)) := by
  sorry

/-- **Exact column-27 prime-square formula (first counterexample column to Conjecture (1)).**
For every prime `p ≥ 17`, `T(p^2, 27) = 2 * 1133^(p - 1) = 2 * 11^(p - 1) * 103^(p - 1)` (even),
whereas the least odd integer with `p^2` divisors and `27` maximal `2`-dense divisor blocks is
`oddT(p^2, 27) = 1651^(p - 1) = 13^(p - 1) * 127^(p - 1)`. In particular, at `p = 17` (`n = 289`),
`T(289, 27) = 2 * 1133^16` is even. -/
theorem col27_prime_square_exact (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p) :
    T (p ^ 2) 27 = 2 * 1133 ^ (p - 1) ∧ Even (T (p ^ 2) 27) ∧
      oddT (p ^ 2) 27 = 1651 ^ (p - 1) := by
  sorry

/-- **Sharpness of column `27` on prime-square rows.** For every prime `p ≥ 17` and every
`3 ≤ k ≤ 26` with `T(p^2, k) > 0`, `T(p^2, k)` is odd. Thus `k = 27` is the exact least
counterexample column to Hoft's Conjecture (1) on all prime-square rows `p^2` (`p ≥ 17`). -/
theorem prime_square_odd_below_27 (p k : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p)
    (hk3 : 3 ≤ k) (hk26 : k ≤ 26) (hpos : 0 < T (p ^ 2) k) :
    Odd (T (p ^ 2) k) := by
  sorry

/-- **Exact column-33 prime-square formula.** For every prime `p ≥ 19`,
`T(p^2, 33) = 2 * 371^(p - 1) = 2 * 7^(p - 1) * 53^(p - 1)` (even), whereas
`oddT(p^2, 33) = 1147^(p - 1) = 31^(p - 1) * 37^(p - 1)`. In particular, the even-to-odd ratio
`T(p^2, 33) / oddT(p^2, 33) = 2 * (371 / 1147)^(p - 1)` decays exponentially to `0`. -/
theorem col33_prime_square_exact (p : ℕ) (hp : p.Prime) (hp19 : 19 ≤ p) :
    T (p ^ 2) 33 = 2 * 371 ^ (p - 1) ∧ Even (T (p ^ 2) 33) ∧
      oddT (p ^ 2) 33 = 1147 ^ (p - 1) := by
  sorry

/-- **Exact column-55 prime-square formula.** For every prime `p ≥ 29`,
`T(p^2, 55) = 2 * 329^(p - 1) = 2 * 7^(p - 1) * 47^(p - 1)` (even), and for every prime `p ≥ 31`,
`oddT(p^2, 55) = 695^(p - 1) = 5^(p - 1) * 139^(p - 1)`. -/
theorem col55_prime_square_exact :
    (∀ p : ℕ, p.Prime → 29 ≤ p →
      T (p ^ 2) 55 = 2 * 329 ^ (p - 1) ∧ Even (T (p ^ 2) 55)) ∧
    (∀ p : ℕ, p.Prime → 31 ≤ p → oddT (p ^ 2) 55 = 695 ^ (p - 1)) := by
  sorry

/-- **Unconditional refutation of Hoft's Conjecture (1) (OEIS A400412).**
It is false that for all `3 ≤ k ≤ n` with `T(n, k) > 0`, `T(n, k)` is odd: at `n = 17^2 = 289`
and `k = 27`, `T(289, 27) = 2 * 1133^16 > 0` is even (and likewise infinitely often across
`n = p^2` in columns `k = 27, 33, 55`). -/
theorem hoft_conjecture_one_false :
    ¬ ∀ n k : ℕ, 3 ≤ k → k ≤ n → 0 < T n k → Odd (T n k) := by
  sorry

end OeisA400412

end
