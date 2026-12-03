module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev

/-!
# Parity, Support, and Non-Monotonicity of the Symmetric Representation Triangle OEIS A400412

We resolve the open problems of Hartmut F. W. Hoft (OEIS A400412, September 25, 2026) on the
triangle `T(n, k)` (`1 ≤ k ≤ n`), defined as the least positive integer `v` with `n` odd divisors
and `k` parts in Omar E. Pol's symmetric representation `SRS(v)` of `σ(v)` (equivalently, `k`
maximal `2`-dense sublists of the sorted positive divisors of `v`, OEIS A237271), or `0` if no
such integer exists.

## Main Results

1. `srsParts_eq_twoDenseBlocks` and `T_eq_srs_sInf`: Self-contained formalization of the
   equivalence between Pol's symmetric-representation Dyck-path part count and Hoft's maximal
   `2`-dense divisor-block count for all `v ≥ 1`, identifying both definitions of `T(n, k)`.
2. `vanishing_and_prime_rows` and `col1_and_col2_classification`: Domain vanishing `T(n, k) = 0`
   for `k > n` and for odd `n` with even `k`; exact prime-row evaluations `T(p, 1) = 2 * 3^(p-1)`,
   `T(p, p) = 3^(p-1)`, and `T(p, k) = 0` for `1 < k < p`; and complete parity and closed-form
   characterizations of columns `k = 1` and `k = 2`.
3. `col3_classification_and_odd` and `row8_col3_eq`: Complete resolution of column `k = 3`: for
   every `n ≥ 1`, `T(n, 3) > 0` iff `n = 3` or `n ≥ 4` is composite; `T(n, 3)` is always odd
   (confirming Conjecture (1) throughout column `3`); `T(8, 3) = 135`; and for every `n ≠ 8` with
   `T(n, 3) > 0`, `T(n, 3)` equals the least odd integer with `n` divisors (OEIS A038547), with
   `105 = 3 * 5 * 7` the unique odd-primorial-power exception.
4. `hoft_conjecture_two` and `twice_prime_support_and_odd`: Unconditional proof of Hoft's
   Conjecture (2) that `T(2 * p, k) = 0` for every prime `p` and every even `k` with `4 ≤ k < p`
   (in particular `T(10, 4) = 0`), exact characterization of the positive support of row `2 * p`
   for every prime `p`, and unconditional proof that Conjecture (1) holds on every row `2 * p`.
5. `col27_prime_square_exact`, `prime_square_odd_below_27`, `col33_prime_square_exact`,
   `col55_prime_square_exact`, and `hoft_conjecture_one_false`: Unconditional refutation of Hoft's
   Conjecture (1) across infinitely many prime-square rows `n = p^2` in columns `k = 27, 33, 55`
   via quadratic near-resonance `q_2 ≈ q_1^2`, with exact closed forms for both `T(p^2, k)` and
   the least odd realization `oddT(p^2, k)` exhibiting exponential ratio decay to `0`, and proof
   that `k = 27` is the sharp first counterexample column on prime-square rows (`p ≥ 17`).
6. `column_infinitely_nonmonotone`: Unconditional proof that for every column `k ≥ 1`, the
   sequence of positive values in column `k` contains both infinitely many strict inversions and
   infinitely many strict ascents.
-/

@[expose] public section

namespace OeisA400412

/-! ## Section 1: Public Definitions -/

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

/-! ## Section 2: General `M`-Dense Block Counting and Odd-Divisor Reduction -/

/-- Recursive count of maximal `M`-dense contiguous blocks of a sorted list of natural numbers. -/
private def countBlocks (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if M * a < b then 1 else 0) + countBlocks M (b :: rest)

/-- Number of maximal `M`-dense blocks of the sorted elements of a finite set `S : Finset ℕ`. -/
private def finsetBlocks (M : ℕ) (S : Finset ℕ) : ℕ :=
  countBlocks M (S.sort (· ≤ ·))

private lemma countTwoDenseBlocks_eq_countBlocks (l : List ℕ) :
    countTwoDenseBlocks l = countBlocks 2 l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [countTwoDenseBlocks, countBlocks, ih]

private lemma twoDenseBlocks_eq_finsetBlocks (v : ℕ) :
    twoDenseBlocks v = finsetBlocks 2 v.divisors :=
  countTwoDenseBlocks_eq_countBlocks _

/-- Set of strict `M`-gap left endpoints of a finite set `S : Finset ℕ`: elements `a ∈ S` for
which some element of `S` exceeds `a`, yet no element of `S` lies in `(a, M * a]`. -/
private def gapSet (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun a => (∃ x ∈ S, a < x) ∧ ∀ x ∈ S, a < x → M * a < x)

private lemma countBlocks_eq_one_add_card_gapSet (M : ℕ) :
    ∀ {l : List ℕ}, l ≠ [] → l.Pairwise (· < ·) →
      countBlocks M l = 1 + (gapSet M l.toFinset).card
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
    have hgap : gapSet M ({a} : Finset ℕ) = ∅ := by
      ext x
      simp only [gapSet, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl ⟨y, hy, hlt⟩
      omega
    simp [countBlocks, hgap]
  | a :: b :: tl, _, hpw => by
    have hpw_cons := List.pairwise_cons.mp hpw
    have hab : a < b := hpw_cons.1 b List.mem_cons_self
    have ha_lt : ∀ x ∈ b :: tl, a < x := hpw_cons.1
    have hpw_tail : (b :: tl).Pairwise (· < ·) := hpw_cons.2
    have ih := countBlocks_eq_one_add_card_gapSet M (List.cons_ne_nil b tl) hpw_tail
    have ha_not_mem : a ∉ (b :: tl).toFinset := by
      intro hmem
      exact absurd (ha_lt a (List.mem_toFinset.mp hmem)) (lt_irrefl a)
    have hto : (a :: b :: tl).toFinset = insert a (b :: tl).toFinset := by
      simp
    have htail_same : ∀ x ∈ (b :: tl).toFinset,
        ((∃ y ∈ insert a (b :: tl).toFinset, x < y) ∧
          ∀ y ∈ insert a (b :: tl).toFinset, x < y → M * x < y) ↔
        ((∃ y ∈ (b :: tl).toFinset, x < y) ∧
          ∀ y ∈ (b :: tl).toFinset, x < y → M * x < y) := by
      intro x hx
      have hax : a < x := ha_lt x (List.mem_toFinset.mp hx)
      constructor
      · rintro ⟨⟨y, hy, hxy⟩, hall⟩
        refine ⟨⟨y, ?_, hxy⟩, fun z hz hxz => hall z (Finset.mem_insert_of_mem hz) hxz⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · omega
        · exact hy'
      · rintro ⟨⟨y, hy, hxy⟩, hall⟩
        refine ⟨⟨y, Finset.mem_insert_of_mem hy, hxy⟩, fun z hz hxz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · omega
        · exact hall z hz' hxz
    have ha_iff :
        ((∃ y ∈ insert a (b :: tl).toFinset, a < y) ∧
          ∀ y ∈ insert a (b :: tl).toFinset, a < y → M * a < y) ↔ M * a < b := by
      constructor
      · rintro ⟨_, hall⟩
        exact hall b (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)) hab
      · intro hMab
        refine ⟨⟨b, Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self), hab⟩,
          fun z hz haz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · omega
        · rcases List.mem_cons.mp (List.mem_toFinset.mp hz') with rfl | hztl
          · exact hMab
          · have hbz : b < z := (List.pairwise_cons.mp hpw_tail).1 z hztl
            omega
    rw [countBlocks, ih, hto]
    have hgs : gapSet M (insert a (b :: tl).toFinset) =
        Finset.filter
          (fun x => (∃ y ∈ insert a (b :: tl).toFinset, x < y) ∧
            ∀ y ∈ insert a (b :: tl).toFinset, x < y → M * x < y)
          (insert a (b :: tl).toFinset) := rfl
    rw [hgs, Finset.filter_insert]
    have hfilt_eq :
        Finset.filter
          (fun x => (∃ y ∈ insert a (b :: tl).toFinset, x < y) ∧
            ∀ y ∈ insert a (b :: tl).toFinset, x < y → M * x < y)
          (b :: tl).toFinset = gapSet M (b :: tl).toFinset :=
      Finset.filter_congr htail_same
    by_cases hM : M * a < b
    · have ha_cond := ha_iff.mpr hM
      rw [if_pos hM, if_pos ha_cond, hfilt_eq, Finset.card_insert_of_notMem]
      · omega
      · intro h
        exact ha_not_mem (Finset.mem_of_mem_filter a h)
    · have ha_ncond : ¬ ((∃ y ∈ insert a (b :: tl).toFinset, a < y) ∧
          ∀ y ∈ insert a (b :: tl).toFinset, a < y → M * a < y) :=
        fun hc => hM (ha_iff.mp hc)
      rw [if_neg hM, if_neg ha_ncond, hfilt_eq]
      omega

private lemma finsetBlocks_eq_one_add_card_gapSet (M : ℕ) {S : Finset ℕ} (hS : S.Nonempty) :
    finsetBlocks M S = 1 + (gapSet M S).card := by
  unfold finsetBlocks
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro heq
    have hcard : S.card = 0 := by
      rw [← Finset.length_sort (· ≤ ·), heq, List.length_nil]
    exact hS.ne_empty (Finset.card_eq_zero.mp hcard)
  have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij
      have hne' := List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) i j hi hj hij
      exact lt_of_le_of_ne hle hne')
  have hto : (S.sort (· ≤ ·)).toFinset = S := S.sort_toFinset (· ≤ ·)
  rw [countBlocks_eq_one_add_card_gapSet M hne hpw, hto]

private lemma finsetBlocks_pos_and_le_card (M : ℕ) {S : Finset ℕ} (hS : S.Nonempty) :
    1 ≤ finsetBlocks M S ∧ finsetBlocks M S ≤ S.card := by
  rw [finsetBlocks_eq_one_add_card_gapSet M hS]
  refine ⟨by omega, ?_⟩
  set mx := S.max' hS
  have hmx_mem : mx ∈ S := S.max'_mem hS
  have hmx_le : ∀ x ∈ S, x ≤ mx := fun x hx => S.le_max' x hx
  have hsub : gapSet M S ⊆ S.erase mx := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    refine Finset.mem_erase.mpr ⟨?_, ha'.1⟩
    rintro rfl
    rcases ha'.2.1 with ⟨x, hx, hlt⟩
    exact absurd (hmx_le x hx) (not_le.mpr hlt)
  have hcard_le : (gapSet M S).card ≤ (S.erase mx).card := Finset.card_le_card hsub
  have herase : (S.erase mx).card + 1 = S.card := Finset.card_erase_add_one hmx_mem
  omega

private lemma finsetBlocks_anti {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (S : Finset ℕ) :
    finsetBlocks M₂ S ≤ finsetBlocks M₁ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [finsetBlocks, countBlocks]
  · rw [finsetBlocks_eq_one_add_card_gapSet M₁ hS, finsetBlocks_eq_one_add_card_gapSet M₂ hS]
    have hsub : gapSet M₂ S ⊆ gapSet M₁ S := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨ha'.1, ha'.2.1, fun x hx hax => ?_⟩
      have h2 : M₂ * a < x := ha'.2.2 x hx hax
      exact lt_of_le_of_lt (Nat.mul_le_mul_right a hM) h2
    exact Nat.add_le_add_left (Finset.card_le_card hsub) 1

/-- Writing any positive integer `v` as `2^e * m` with `m` odd. -/
private lemma exists_eq_two_pow_mul_odd {v : ℕ} (hv : 0 < v) :
    ∃ e m : ℕ, Odd m ∧ v = 2 ^ e * m := by
  refine ⟨v.factorization 2, v / 2 ^ v.factorization 2, ?_, ?_⟩
  · have hdvd : 2 ^ v.factorization 2 ∣ v := Nat.ordProj_dvd v 2
    have hnot : ¬ 2 ∣ v / 2 ^ v.factorization 2 :=
      Nat.not_dvd_ordCompl Nat.prime_two hv.ne'
    exact Nat.not_even_iff_odd.mp (fun hev => hnot hev.two_dvd)
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd v 2)).symm

private lemma divisors_two_pow_mul_odd_iff {e m x : ℕ} (hm : Odd m) :
    x ∈ (2 ^ e * m).divisors ↔ ∃ j ≤ e, ∃ d ∈ m.divisors, x = 2 ^ j * d := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hv0 : 2 ^ e * m ≠ 0 := mul_ne_zero (by positivity) hm0
  have hcop : Nat.Coprime (2 ^ e) m := hm.coprime_two_left.pow_left e
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    rw [Nat.dvd_mul] at hdvd
    rcases hdvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₁
    exact ⟨j, hj, d₂, Nat.mem_divisors.mpr ⟨hd₂, hm0⟩, rfl⟩
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 hj) (Nat.dvd_of_mem_divisors hd), hv0⟩

private lemma oddDivisorCount_two_pow_mul (e : ℕ) {m : ℕ} (hm : Odd m) :
    oddDivisorCount (2 ^ e * m) = m.divisors.card := by
  unfold oddDivisorCount
  have hset : ((2 ^ e * m).divisors.filter Odd) = m.divisors := by
    ext x
    simp only [Finset.mem_filter, divisors_two_pow_mul_odd_iff hm]
    constructor
    · rintro ⟨⟨j, _, d, hd, rfl⟩, hodd⟩
      cases j with
      | zero => simpa using hd
      | succ j' =>
        exfalso
        have hev : Even (2 ^ (j' + 1) * d) := ⟨2 ^ j' * d, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hodd) hev
    · intro hd
      refine ⟨⟨0, Nat.zero_le e, x, hd, by simp⟩, hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)⟩
  rw [hset]

private lemma oddDivisorCount_odd {m : ℕ} (hm : Odd m) :
    oddDivisorCount m = m.divisors.card := by
  simpa using oddDivisorCount_two_pow_mul 0 hm

/-- Exact reduction of `twoDenseBlocks (2^e * m)` (for odd `m`) to `2^(e+1)`-dense blocks of the
divisors of `m`: the dyadic chain `d, 2d, ..., 2^e d` has consecutive ratios `2`, so gaps of
`2^e * m` correspond bijectively (via `d ↦ 2^e * d`) to `2^(e+1)`-gaps of `m.divisors`. -/
private lemma twoDenseBlocks_two_pow_mul (e : ℕ) {m : ℕ} (hm : Odd m) :
    twoDenseBlocks (2 ^ e * m) = finsetBlocks (2 ^ (e + 1)) m.divisors := by
  have hm_ne : m.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩
  have hv_ne : (2 ^ e * m).divisors.Nonempty :=
    ⟨1, Nat.one_mem_divisors.mpr (mul_ne_zero (by positivity) hm.pos.ne')⟩
  rw [twoDenseBlocks_eq_finsetBlocks, finsetBlocks_eq_one_add_card_gapSet 2 hv_ne,
    finsetBlocks_eq_one_add_card_gapSet (2 ^ (e + 1)) hm_ne]
  congr 1
  have himg : gapSet 2 (2 ^ e * m).divisors =
      (gapSet (2 ^ (e + 1)) m.divisors).image (fun d => 2 ^ e * d) := by
    ext x
    simp only [gapSet, Finset.mem_filter, Finset.mem_image, divisors_two_pow_mul_odd_iff hm]
    constructor
    · rintro ⟨⟨j, hj, d, hd, rfl⟩, ⟨y, ⟨jy, hjy, dy, hdy, rfl⟩, hxy⟩, hall⟩
      have hje : j = e := by
        by_contra hne
        have hjlt : j + 1 ≤ e := by omega
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hlt : 2 ^ j * d < 2 ^ (j + 1) * d := by
          have hpos_jd : 0 < 2 ^ j * d := Nat.mul_pos (Nat.pow_pos (by omega)) hdpos
          rw [pow_succ', mul_assoc]
          omega
        have hgt : 2 * (2 ^ j * d) < 2 ^ (j + 1) * d :=
          hall (2 ^ (j + 1) * d) ⟨j + 1, hjlt, d, hd, rfl⟩ hlt
        have heq_pow : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by rw [pow_succ', mul_assoc]
        omega
      rw [hje] at hxy hall ⊢
      refine ⟨d, ⟨hd, ⟨dy, hdy, ?_⟩, fun d' hd' hdd' => ?_⟩, rfl⟩
      · have hle : 2 ^ jy * dy ≤ 2 ^ e * dy :=
          Nat.mul_le_mul_right dy (Nat.pow_le_pow_right (by omega) hjy)
        exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hxy hle) (Nat.zero_le _)
      · have hpos : 0 < 2 ^ e := by positivity
        have hgt := hall d' ⟨0, Nat.zero_le e, d', hd', by simp⟩ (by
          by_contra hle
          have hle0 : d' ≤ 2 ^ e * d := by omega
          have hdyad : ∀ t : ℕ, d < d' → d' ≤ 2 ^ t * d →
              ∃ k ≤ t, 2 ^ t * d < 2 ^ k * d' ∧ 2 ^ k * d' ≤ 2 * (2 ^ t * d) := by
            intro t hlt_d
            induction t with
            | zero =>
              intro h0
              simp only [pow_zero, one_mul] at h0
              omega
            | succ t' iht =>
              intro ht
              by_cases hle' : d' ≤ 2 ^ t' * d
              · rcases iht hle' with ⟨k, hk, hk1, hk2⟩
                refine ⟨k + 1, by omega, ?_, ?_⟩
                · have hL : 2 ^ (t' + 1) * d = 2 * (2 ^ t' * d) := by rw [pow_succ', mul_assoc]
                  have hR : 2 ^ (k + 1) * d' = 2 * (2 ^ k * d') := by rw [pow_succ', mul_assoc]
                  omega
                · have hL : 2 ^ (t' + 1) * d = 2 * (2 ^ t' * d) := by rw [pow_succ', mul_assoc]
                  have hR : 2 ^ (k + 1) * d' = 2 * (2 ^ k * d') := by rw [pow_succ', mul_assoc]
                  omega
              · refine ⟨1, by omega, ?_, ?_⟩
                · have hL : 2 ^ (t' + 1) * d = 2 * (2 ^ t' * d) := by rw [pow_succ', mul_assoc]
                  have hR : 2 ^ 1 * d' = 2 * d' := by ring
                  omega
                · have hR : 2 ^ 1 * d' = 2 * d' := by ring
                  have hL : 2 ^ (t' + 1) * d = 2 * (2 ^ t' * d) := by rw [pow_succ', mul_assoc]
                  omega
          rcases hdyad e hdd' hle0 with ⟨k, hk, hk1, hk2⟩
          have hk3 := hall (2 ^ k * d') ⟨k, hk, d', hd', rfl⟩ hk1
          omega)
        rw [pow_succ', mul_assoc]
        exact hgt
    · rintro ⟨d, ⟨hd, ⟨dy, hdy, hddy⟩, hall⟩, rfl⟩
      have hpe : 0 < 2 ^ e := by positivity
      refine ⟨⟨e, le_rfl, d, hd, rfl⟩,
        ⟨2 ^ e * dy, ⟨e, le_rfl, dy, hdy, rfl⟩, Nat.mul_lt_mul_of_pos_left hddy hpe⟩, ?_⟩
      rintro _ ⟨jy, hjy, d', hd', rfl⟩ hlt
      have hdd' : d < d' := by
        have hle : 2 ^ jy * d' ≤ 2 ^ e * d' :=
          Nat.mul_le_mul_right d' (Nat.pow_le_pow_right (by omega) hjy)
        exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hle) (Nat.zero_le _)
      have hgap : 2 ^ (e + 1) * d < d' := hall d' hd' hdd'
      have hpjy : 1 ≤ 2 ^ jy := Nat.one_le_pow jy 2 (by omega)
      calc
        2 * (2 ^ e * d) = 2 ^ (e + 1) * d := by rw [pow_succ']; ring
        _ < d' := hgap
        _ = 1 * d' := (one_mul d').symm
        _ ≤ 2 ^ jy * d' := Nat.mul_le_mul_right d' hpjy
  rw [himg, Finset.card_image_of_injective]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hab

private lemma twoDenseBlocks_pos_and_le_oddDivisorCount {v : ℕ} (hv : 0 < v) :
    1 ≤ twoDenseBlocks v ∧ twoDenseBlocks v ≤ oddDivisorCount v := by
  obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hv
  rw [twoDenseBlocks_two_pow_mul e hm, oddDivisorCount_two_pow_mul e hm]
  exact finsetBlocks_pos_and_le_card (2 ^ (e + 1)) ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩

/-- Least divisor of `m` strictly greater than `a`, or `0` if none exists. -/
private def nextDiv (m a : ℕ) : ℕ :=
  if h : (m.divisors.filter (fun x => a < x)).Nonempty then
    (m.divisors.filter (fun x => a < x)).min' h
  else 0

private lemma nextDiv_spec {M m a : ℕ} (ha : a ∈ gapSet M m.divisors) :
    nextDiv m a ∈ m.divisors ∧ a < nextDiv m a ∧ M * a < nextDiv m a ∧
      ∀ x ∈ m.divisors, a < x → nextDiv m a ≤ x := by
  have ha' := Finset.mem_filter.mp ha
  have hne : (m.divisors.filter (fun x => a < x)).Nonempty := by
    rcases ha'.2.1 with ⟨x, hx, hax⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩⟩
  have hmem : nextDiv m a ∈ m.divisors.filter (fun x => a < x) := by
    simp only [nextDiv, dif_pos hne]
    exact Finset.min'_mem _ hne
  have hmem' := Finset.mem_filter.mp hmem
  refine ⟨hmem'.1, hmem'.2, ha'.2.2 _ hmem'.1 hmem'.2, fun x hx hax => ?_⟩
  simp only [nextDiv, dif_pos hne]
  exact Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hax⟩)

private lemma div_mem_divisors_of_dvd {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    m / d ∈ m.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hm.ne'⟩

private lemma div_lt_div_of_dvd {m u w : ℕ} (hm : 0 < m) (hu : u ∣ m) (hw : w ∣ m) (hlt : u < w) :
    m / w < m / u := by
  have hu_eq : u * (m / u) = m := Nat.mul_div_cancel' hu
  have hw_eq : w * (m / w) = m := Nat.mul_div_cancel' hw
  have hmu_pos : 0 < m / u := Nat.pos_of_mem_divisors (div_mem_divisors_of_dvd hm hu)
  by_contra hge
  have h1 : u * (m / u) < w * (m / w) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hmu_pos) (Nat.mul_le_mul_left w (by omega))
  omega

/-- Complement involution `a ↦ m / nextDiv m a` on `gapSet M m.divisors`. -/
private def gapDual (m a : ℕ) : ℕ :=
  m / nextDiv m a

private lemma gapDual_spec {M m a : ℕ} (hm : 0 < m) (ha : a ∈ gapSet M m.divisors) :
    gapDual m a ∈ gapSet M m.divisors ∧ nextDiv m (gapDual m a) = m / a ∧
      gapDual m (gapDual m a) = a ∧ m / gapDual m a = nextDiv m a := by
  have ha_dvd : a ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  obtain ⟨hb_div, hab, hMab, hb_min⟩ := nextDiv_spec ha
  set b := nextDiv m a
  have hb_dvd : b ∣ m := Nat.dvd_of_mem_divisors hb_div
  have hmb_div : m / b ∈ m.divisors := div_mem_divisors_of_dvd hm hb_dvd
  have hma_div : m / a ∈ m.divisors := div_mem_divisors_of_dvd hm ha_dvd
  have hmb_lt_ma : m / b < m / a := div_lt_div_of_dvd hm ha_dvd hb_dvd hab
  have ha_eq : a * (m / a) = m := Nat.mul_div_cancel' ha_dvd
  have hb_eq : b * (m / b) = m := Nat.mul_div_cancel' hb_dvd
  have hma_le : ∀ y ∈ m.divisors, m / b < y → m / a ≤ y := by
    intro y hy hlt
    have hy_dvd : y ∣ m := Nat.dvd_of_mem_divisors hy
    have hmy_div : m / y ∈ m.divisors := div_mem_divisors_of_dvd hm hy_dvd
    have hmy_lt_b : m / y < b := by
      have h := div_lt_div_of_dvd hm (Nat.div_dvd_of_dvd hb_dvd) hy_dvd hlt
      rwa [Nat.div_div_self hb_dvd hm.ne'] at h
    have hmy_le_a : m / y ≤ a := by
      by_contra hgt
      exact absurd (hb_min (m / y) hmy_div (by omega)) (by omega)
    rcases eq_or_lt_of_le hmy_le_a with heq | hlt'
    · have hy_eq : y = m / a := by rw [← heq, Nat.div_div_self hy_dvd hm.ne']
      omega
    · have h := div_lt_div_of_dvd hm (Nat.div_dvd_of_dvd hy_dvd) ha_dvd hlt'
      rw [Nat.div_div_self hy_dvd hm.ne'] at h
      omega
  have hM_comp : M * (m / b) < m / a := by
    have hmb_pos : 0 < m / b := Nat.pos_of_mem_divisors hmb_div
    have h2 : M * a * (m / b) < b * (m / b) := Nat.mul_lt_mul_of_pos_right hMab hmb_pos
    have h3 : a * (M * (m / b)) < a * (m / a) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le a)
  have hgap_mb : gapDual m a ∈ gapSet M m.divisors :=
    Finset.mem_filter.mpr ⟨hmb_div, ⟨m / a, hma_div, hmb_lt_ma⟩,
      fun y hy hlt => lt_of_lt_of_le hM_comp (hma_le y hy hlt)⟩
  have hnext_mb : nextDiv m (gapDual m a) = m / a := by
    obtain ⟨hn_div, hn_gt, _, hn_min⟩ := nextDiv_spec hgap_mb
    exact le_antisymm (hn_min (m / a) hma_div hmb_lt_ma) (hma_le _ hn_div hn_gt)
  refine ⟨hgap_mb, hnext_mb, ?_, Nat.div_div_self hb_dvd hm.ne'⟩
  change m / nextDiv m (gapDual m a) = a
  rw [hnext_mb]
  exact Nat.div_div_self ha_dvd hm.ne'

private lemma isSquare_of_odd_divisors_card {m : ℕ} (hm : 0 < m) (hodd : Odd m.divisors.card) :
    IsSquare m := by
  have hd_invol : ∀ d ∈ m.divisors, m / d ∈ m.divisors ∧ m / (m / d) = d := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact ⟨div_mem_divisors_of_dvd hm hdvd, Nat.div_div_self hdvd hm.ne'⟩
  by_contra hnsq
  have hno_fix : ∀ d ∈ m.divisors, m / d ≠ d := by
    intro d hd heq
    apply hnsq
    refine ⟨d, ?_⟩
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [heq] at hmul
    exact hmul.symm
  set Dlt := m.divisors.filter (fun d => d < m / d)
  set Dgt := m.divisors.filter (fun d => m / d < d)
  have hpart : m.divisors = Dlt ∪ Dgt := by
    ext d
    simp only [Dlt, Dgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_or_gt_of_ne (hno_fix d hd).symm with h1 | h2
      · exact Or.inl ⟨hd, h1⟩
      · exact Or.inr ⟨hd, h2⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint Dlt Dgt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hbij : Dlt.card = Dgt.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(hd_invol d hd'.1).1, by rw [(hd_invol d hd'.1).2]; exact hd'.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [← (hd_invol d₁ (Finset.mem_filter.mp hd₁).1).2,
        ← (hd_invol d₂ (Finset.mem_filter.mp hd₂).1).2, heq]
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      exact ⟨m / b, Finset.mem_filter.mpr ⟨(hd_invol b hb'.1).1,
        by rw [(hd_invol b hb'.1).2]; exact hb'.2⟩, (hd_invol b hb'.1).2⟩
  have hev : Even m.divisors.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij]
    exact ⟨Dlt.card, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma even_card_gapSet_of_odd_divisors (M : ℕ) {m : ℕ} (hm : 0 < m)
    (hodd : Odd m.divisors.card) : Even (gapSet M m.divisors).card := by
  obtain ⟨r, rfl⟩ := isSquare_of_odd_divisors_card hm hodd
  have hr : 0 < r := by
    by_contra hz
    have hr0 : r = 0 := by omega
    rw [hr0] at hm
    exact lt_irrefl 0 hm
  have hno_fix : ∀ a ∈ gapSet M (r * r).divisors, gapDual (r * r) a ≠ a := by
    intro a ha heq
    have ha_dvd : a ∣ r * r := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
    obtain ⟨_, hab, _, hb_min⟩ := nextDiv_spec ha
    have hba : nextDiv (r * r) a = r * r / a := by
      rw [← (gapDual_spec hm ha).2.2.2, heq]
    have hr_div : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, hm.ne'⟩
    have hmul : a * (r * r / a) = r * r := Nat.mul_div_cancel' ha_dvd
    rcases lt_trichotomy a r with har | heqr | hra
    · have hle : r * r / a ≤ r := hba ▸ hb_min r hr_div har
      nlinarith
    · rw [heqr, Nat.mul_div_cancel_left r hr] at hba
      rw [heqr] at hab
      omega
    · nlinarith
  set G := gapSet M (r * r).divisors
  set Glt := G.filter (fun a => a < gapDual (r * r) a)
  set Ggt := G.filter (fun a => gapDual (r * r) a < a)
  have hpart : G = Glt ∪ Ggt := by
    ext a
    simp only [Glt, Ggt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_or_gt_of_ne (hno_fix a ha).symm with h1 | h2
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr ⟨ha, h2⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint Glt Ggt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hbij : Glt.card = Ggt.card := by
    refine Finset.card_bij (fun a _ => gapDual (r * r) a) ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hsp := gapDual_spec hm ha'.1
      exact Finset.mem_filter.mpr ⟨hsp.1, by rw [hsp.2.2.1]; exact ha'.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← (gapDual_spec hm (Finset.mem_filter.mp ha₁).1).2.2.1,
        ← (gapDual_spec hm (Finset.mem_filter.mp ha₂).1).2.2.1, heq]
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hsp := gapDual_spec hm hb'.1
      exact ⟨gapDual (r * r) b, Finset.mem_filter.mpr ⟨hsp.1,
        by rw [hsp.2.2.1]; exact hb'.2⟩, hsp.2.2.1⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij]
  exact ⟨Glt.card, rfl⟩

private lemma odd_twoDenseBlocks_of_odd_oddDivisorCount {v : ℕ} (hv : 0 < v)
    (hodd : Odd (oddDivisorCount v)) : Odd (twoDenseBlocks v) := by
  obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hv
  rw [oddDivisorCount_two_pow_mul e hm] at hodd
  rw [twoDenseBlocks_two_pow_mul e hm,
    finsetBlocks_eq_one_add_card_gapSet (2 ^ (e + 1)) ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩]
  rcases even_card_gapSet_of_odd_divisors (2 ^ (e + 1)) hm.pos hodd with ⟨c, hc⟩
  exact ⟨c, by omega⟩

/-! ## Section 3: Symmetric Representation of Sigma Equivalence -/

private lemma srsRowBound_spec {v r : ℕ} :
    r ≤ srsRowBound v ↔ r * (r + 1) ≤ 2 * v := by
  unfold srsRowBound
  constructor
  · intro hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have h1 : 2 * r + 1 ≤ Nat.sqrt (8 * v + 1) := by omega
      have h2 : (2 * r + 1) * (2 * r + 1) ≤ 8 * v + 1 := Nat.le_sqrt.mp h1
      nlinarith
  · intro hr
    have h2 : (2 * r + 1) * (2 * r + 1) ≤ 8 * v + 1 := by nlinarith
    have h1 : 2 * r + 1 ≤ Nat.sqrt (8 * v + 1) := Nat.le_sqrt.mpr h2
    omega

private lemma srsRowBound_pos {v : ℕ} (hv : 1 ≤ v) : 1 ≤ srsRowBound v :=
  srsRowBound_spec.mpr (by linarith)

/-- Exact interval-covering formula for Pol's diagonal width `srsWidth (2^e * m) j` (with `m`
odd): `srsWidth (2^e * m) j` equals the count of divisors `d ∣ m` with `d ≤ j < 2^(e+1) * d`. -/
private lemma srsWidth_two_pow_mul_eq_card (e : ℕ) {m : ℕ} (hm : Odd m) (j : ℕ) :
    srsWidth (2 ^ e * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (e + 1) * d)).card : ℤ) := by
  unfold srsWidth
  set v := 2 ^ e * m
  have hpos_set : (Finset.Icc 1 j).filter (fun i => Odd i ∧ i ∣ v) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hi1, hij⟩, hodd, hdvd⟩
      have hcop : Nat.Coprime i (2 ^ e) := hodd.coprime_two_right.pow_right e
      exact ⟨⟨hcop.dvd_of_dvd_mul_left hdvd, hm.pos.ne'⟩, hij⟩
    · rintro ⟨⟨hdvd, _⟩, hij⟩
      have hodd : Odd i := hm.of_dvd_nat hdvd
      exact ⟨⟨hodd.pos, hij⟩, hodd, dvd_mul_of_dvd_right hdvd (2 ^ e)⟩
  have hneg_set : (Finset.Icc 1 j).filter (fun i => ¬ Odd i ∧ i ∣ 2 * v ∧ Odd (2 * v / i)) =
      (m.divisors.filter (fun d => 2 ^ (e + 1) * d ≤ j)).image (fun d => 2 ^ (e + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hij⟩, _, hdvd, hodd_q⟩
      have h2v : 2 * v = 2 ^ (e + 1) * m := by
        simp only [v, pow_succ']
        ring
      set q := 2 * v / i
      have hiq : i * q = 2 ^ (e + 1) * m := by
        rw [← h2v]
        exact Nat.mul_div_cancel' hdvd
      have hq_dvd_m : q ∣ m := by
        have hcop : Nat.Coprime q (2 ^ (e + 1)) := hodd_q.coprime_two_right.pow_right (e + 1)
        exact hcop.dvd_of_dvd_mul_left ⟨i, by linarith⟩
      obtain ⟨d, hd⟩ := hq_dvd_m
      have hd_dvd : d ∣ m := ⟨q, by linarith⟩
      have hi_eq : 2 ^ (e + 1) * d = i := by
        have hq_pos : 0 < q := hodd_q.pos
        apply Nat.eq_of_mul_eq_mul_right hq_pos
        calc
          2 ^ (e + 1) * d * q = 2 ^ (e + 1) * (q * d) := by ring
          _ = 2 ^ (e + 1) * m := by rw [← hd]
          _ = i * q := hiq.symm
      exact ⟨d, ⟨⟨hd_dvd, hm.pos.ne'⟩, by rw [hi_eq]; exact hij⟩, hi_eq⟩
    · rintro ⟨d, ⟨⟨hdvd, _⟩, hij⟩, rfl⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm.pos
      have hpe : 0 < 2 ^ (e + 1) := by positivity
      have h2v : 2 * v = 2 ^ (e + 1) * m := by
        simp only [v, pow_succ']
        ring
      have hnot_odd : ¬ Odd (2 ^ (e + 1) * d) := by
        rw [Nat.not_odd_iff_even, pow_succ']
        exact ⟨2 ^ e * d, by ring⟩
      have hdvd2 : 2 ^ (e + 1) * d ∣ 2 * v := by
        rw [h2v]
        exact Nat.mul_dvd_mul_left (2 ^ (e + 1)) hdvd
      have hq_eq : 2 * v / (2 ^ (e + 1) * d) = m / d := by
        rw [h2v, Nat.mul_div_mul_left m d hpe]
      refine ⟨⟨Nat.mul_pos hpe hd_pos, hij⟩, hnot_odd, hdvd2, ?_⟩
      rw [hq_eq]
      exact hm.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  have hsum_split : ∑ i ∈ Finset.Icc 1 j, srsStep v i =
      (((Finset.Icc 1 j).filter (fun i => Odd i ∧ i ∣ v)).card : ℤ) -
        (((Finset.Icc 1 j).filter (fun i => ¬ Odd i ∧ i ∣ 2 * v ∧ Odd (2 * v / i))).card : ℤ) := by
    have hterm : ∀ i ∈ Finset.Icc 1 j, srsStep v i =
        (if Odd i ∧ i ∣ v then (1 : ℤ) else 0) -
          (if ¬ Odd i ∧ i ∣ 2 * v ∧ Odd (2 * v / i) then (1 : ℤ) else 0) := by
      intro i _
      unfold srsStep
      by_cases ho : Odd i
      · by_cases hd : i ∣ v <;> simp [ho, hd]
      · by_cases hd : i ∣ 2 * v ∧ Odd (2 * v / i) <;> simp [ho, hd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    simp
  rw [hsum_split, hpos_set, hneg_set, Finset.card_image_of_injective _ (fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by positivity) hab)]
  set A := m.divisors.filter (fun d => d ≤ j)
  set B := m.divisors.filter (fun d => 2 ^ (e + 1) * d ≤ j)
  have hBA : B ⊆ A := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have h1 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ 2 (by omega)
    exact Finset.mem_filter.mpr ⟨hd'.1, le_trans (by simpa using Nat.mul_le_mul_right d h1) hd'.2⟩
  have hsdiff : A \ B = m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (e + 1) * d) := by
    ext d
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hdj⟩, hnot⟩
      exact ⟨hd, hdj, Nat.lt_of_not_le (fun hle => hnot ⟨hd, hle⟩)⟩
    · rintro ⟨hd, hdj, hlt⟩
      exact ⟨⟨hd, hdj⟩, fun ⟨_, hle⟩ => absurd hle (not_le.mpr hlt)⟩
  rw [← hsdiff, Finset.card_sdiff_of_subset hBA, Nat.cast_sub (Finset.card_le_card hBA)]

private lemma srsWidth_zero_iff (e : ℕ) {m : ℕ} (hm : Odd m) {j : ℕ} (hj : 1 ≤ j)
    (hjm : j < 2 ^ (e + 1) * m) :
    srsWidth (2 ^ e * m) j = 0 ↔
      ∃ a ∈ gapSet (2 ^ (e + 1)) m.divisors,
        2 ^ (e + 1) * a ≤ j ∧ ∀ x ∈ m.divisors, a < x → j < x := by
  rw [srsWidth_two_pow_mul_eq_card e hm j, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro hempty
    have hlow_ne : (m.divisors.filter (fun d => d ≤ j)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.pos.ne', hj⟩⟩
    set a := (m.divisors.filter (fun d => d ≤ j)).max' hlow_ne
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem _ hlow_ne)
    have hMa_le : 2 ^ (e + 1) * a ≤ j := by
      have h : ¬ (a ≤ j ∧ j < 2 ^ (e + 1) * a) := hempty ha_mem.1
      by_contra hgt
      exact h ⟨ha_mem.2, Nat.lt_of_not_le hgt⟩
    have ha_lt_m : a < m := by
      by_contra hge
      have ham : a = m := le_antisymm (Nat.le_of_dvd hm.pos (Nat.dvd_of_mem_divisors ha_mem.1))
        (by omega)
      exact absurd (lt_of_le_of_lt (ham ▸ hMa_le) hjm) (lt_irrefl _)
    have hall : ∀ x ∈ m.divisors, a < x → j < x := by
      intro x hx hax
      by_contra hle
      have hmax := Finset.le_max' (m.divisors.filter (fun d => d ≤ j)) x
        (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      omega
    refine ⟨a, Finset.mem_filter.mpr ⟨ha_mem.1,
      ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.pos.ne'⟩, ha_lt_m⟩,
      fun x hx hax => lt_of_le_of_lt hMa_le (hall x hx hax)⟩, hMa_le, hall⟩
  · rintro ⟨a, _, hMa_le, hall⟩ d hd ⟨_, hjMd⟩
    have hda : d ≤ a := by
      by_contra hgt
      have hlt := hall d hd (by omega)
      omega
    have hMd : 2 ^ (e + 1) * d ≤ j := le_trans (Nat.mul_le_mul_left _ hda) hMa_le
    omega

private def isPosBool (x : ℤ) : Bool :=
  if 0 < x then true else false

private lemma countPosRunsAux_eq_transitions :
    ∀ (b : Bool) (xs : List ℤ),
      countPosRunsAux b xs =
        match xs with
        | [] => 0
        | x :: rest =>
            (if !b && isPosBool x then 1 else 0) + countPosRunsAux (isPosBool x) rest
  | _, [] => rfl
  | false, x :: rest => by
    by_cases hx : 0 < x <;> simp [countPosRunsAux, isPosBool, hx]
  | true, x :: rest => by
    by_cases hx : 0 < x <;> simp [countPosRunsAux, isPosBool, hx]

private lemma countPosRunsAux_append (b : Bool) (xs ys : List ℤ) :
    countPosRunsAux b (xs ++ ys) =
      countPosRunsAux b xs +
        countPosRunsAux (match xs.getLast? with | none => b | some z => isPosBool z) ys := by
  induction xs generalizing b with
  | nil => simp [countPosRunsAux]
  | cons x tl ih =>
    have hlast : (x :: tl).getLast? =
        match tl.getLast? with | none => some x | some z => some z := by
      cases tl with
      | nil => rfl
      | cons y ys =>
        rw [List.getLast?_cons_cons]
        cases h : (y :: ys).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil y ys)
        | some _ => rfl
    rw [List.cons_append, countPosRunsAux_eq_transitions b (x :: (tl ++ ys)),
      countPosRunsAux_eq_transitions b (x :: tl), hlast]
    dsimp only
    rw [ih (isPosBool x)]
    cases tl.getLast? <;> simp [add_assoc]

/-- On `[f 1, ..., f r]` with `f 1 > 0`, `countPosRuns` counts `1` plus upward zero-to-positive
transitions, while `countPosRunsAux` on the reversed half counts downward transitions. -/
private lemma countPosRuns_map_range (f : ℕ → ℤ) :
    ∀ r : ℕ, 1 ≤ r → 0 < f 1 →
      countPosRuns ((List.range r).map (fun idx => f (idx + 1))) =
        1 + ((Finset.Icc 1 (r - 1)).filter (fun j => f j ≤ 0 ∧ 0 < f (j + 1))).card ∧
      countPosRunsAux (isPosBool (f r))
        (((List.range r).map (fun idx => f (idx + 1))).reverse) =
        ((Finset.Icc 1 (r - 1)).filter (fun j => 0 < f j ∧ f (j + 1) ≤ 0)).card := by
  intro r hr hf1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    simp [countPosRuns, countPosRunsAux, isPosBool, hf1]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hrange : (List.range (k + 1 + 1)).map (fun idx => f (idx + 1)) =
        (List.range (k + 1)).map (fun idx => f (idx + 1)) ++ [f (k + 2)] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hlast : ((List.range (k + 1)).map (fun idx => f (idx + 1))).getLast? =
        some (f (k + 1)) := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _
        (List.cons_ne_nil _ _)]
      rfl
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hrev_cons : ∃ rest : List ℤ,
        ((List.range (k + 1)).map (fun idx => f (idx + 1))).reverse = f (k + 1) :: rest := by
      refine ⟨((List.range k).map (fun idx => f (idx + 1))).reverse, ?_⟩
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    constructor
    · unfold countPosRuns at ih1 ⊢
      rw [hrange, countPosRunsAux_append, ih1, hlast]
      simp only [Nat.add_sub_cancel, hIcc, Finset.filter_insert]
      by_cases h1 : 0 < f (k + 1) <;> by_cases h2 : 0 < f (k + 2)
      · have hc : ¬ (f (k + 1) ≤ 0 ∧ 0 < f (k + 2)) := by omega
        rw [if_neg hc]
        simp [countPosRunsAux, isPosBool, h1, h2]
      · have hc : ¬ (f (k + 1) ≤ 0 ∧ 0 < f (k + 2)) := by omega
        rw [if_neg hc]
        simp [countPosRunsAux, isPosBool, h1, h2]
      · have hc : f (k + 1) ≤ 0 ∧ 0 < f (k + 2) := ⟨by omega, h2⟩
        rw [if_pos hc, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_of_mem_filter _ h))]
        simp only [countPosRunsAux, isPosBool, if_neg h1, if_pos h2]
        omega
      · have hc : ¬ (f (k + 1) ≤ 0 ∧ 0 < f (k + 2)) := by omega
        rw [if_neg hc]
        simp [countPosRunsAux, isPosBool, h1, h2]
    · rw [hrange, List.reverse_append, List.reverse_singleton, List.singleton_append,
        countPosRunsAux_eq_transitions]
      simp only [Nat.add_sub_cancel, hIcc, Finset.filter_insert]
      rcases hrev_cons with ⟨rest, hrest⟩
      by_cases h1 : 0 < f (k + 1) <;> by_cases h2 : 0 < f (k + 2)
      · have hc : ¬ (0 < f (k + 1) ∧ f (k + 2) ≤ 0) := by omega
        rw [if_neg hc]
        simp only [isPosBool, if_pos h1, if_pos h2] at ih2 ⊢
        simpa using ih2
      · have hc : 0 < f (k + 1) ∧ f (k + 2) ≤ 0 := ⟨h1, by omega⟩
        rw [if_pos hc, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_of_mem_filter _ h))]
        have ih2' : countPosRunsAux true
            (((List.range (k + 1)).map (fun idx => f (idx + 1))).reverse) =
            ((Finset.Icc 1 k).filter (fun j => 0 < f j ∧ f (j + 1) ≤ 0)).card := by
          simpa [isPosBool, h1] using ih2
        have hstep : countPosRunsAux false
            (((List.range (k + 1)).map (fun idx => f (idx + 1))).reverse) =
            1 + countPosRunsAux true
              (((List.range (k + 1)).map (fun idx => f (idx + 1))).reverse) := by
          rw [hrest]
          simp [countPosRunsAux, h1]
        simp only [isPosBool, if_neg h2]
        have hz : (if (!false && false) = true then (1 : ℕ) else 0) = 0 := rfl
        rw [hz, zero_add, hstep, ih2']
        omega
      · have hc : ¬ (0 < f (k + 1) ∧ f (k + 2) ≤ 0) := by omega
        rw [if_neg hc]
        simp only [isPosBool, if_neg h1, if_pos h2] at ih2 ⊢
        rw [hrest] at ih2 ⊢
        simp only [countPosRunsAux, if_neg h1] at ih2 ⊢
        simpa using ih2
      · have hc : ¬ (0 < f (k + 1) ∧ f (k + 2) ≤ 0) := by omega
        rw [if_neg hc]
        simp only [isPosBool, if_neg h1, if_neg h2] at ih2 ⊢
        simpa using ih2

private lemma srs_down_transitions_card (e : ℕ) {m r : ℕ} (hm : Odd m)
    (hr_lt : r < 2 ^ (e + 1) * m) :
    ((Finset.Icc 1 (r - 1)).filter
      (fun j => 0 < srsWidth (2 ^ e * m) j ∧ srsWidth (2 ^ e * m) (j + 1) ≤ 0)).card =
      ((gapSet (2 ^ (e + 1)) m.divisors).filter (fun a => 2 ^ (e + 1) * a ≤ r)).card := by
  have hMpos : 0 < 2 ^ (e + 1) := Nat.pow_pos (by omega)
  have hM2 : 2 ≤ 2 ^ (e + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ e + 1)
  have hw_nonneg : ∀ j, 0 ≤ srsWidth (2 ^ e * m) j := fun j => by
    rw [srsWidth_two_pow_mul_eq_card e hm j]; exact Nat.cast_nonneg _
  refine (Finset.card_bij (fun a _ => 2 ^ (e + 1) * a - 1) ?_ ?_ ?_).symm
  · intro a ha
    obtain ⟨ha_gap, hMar⟩ := Finset.mem_filter.mp ha
    have ha_div := (Finset.mem_filter.mp ha_gap).1
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha_div
    have hMa2 : 2 ≤ 2 ^ (e + 1) * a := by nlinarith
    have hsub1 : 2 ^ (e + 1) * a - 1 + 1 = 2 ^ (e + 1) * a := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [srsWidth_two_pow_mul_eq_card e hm (2 ^ (e + 1) * a - 1)]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,
        Finset.mem_filter.mpr ⟨ha_div, by nlinarith, by omega⟩⟩)
    · rw [hsub1]
      have hz := (srsWidth_zero_iff e hm (by omega) (by omega)).mpr
        ⟨a, ha_gap, le_rfl, (Finset.mem_filter.mp ha_gap).2.2⟩
      omega
  · intro a₁ ha₁ a₂ ha₂ heq
    have hp1 : 0 < a₁ :=
      Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
    have hp2 : 0 < a₂ :=
      Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
    have h1 : 1 ≤ 2 ^ (e + 1) * a₁ := Nat.mul_pos hMpos hp1
    have h2 : 1 ≤ 2 ^ (e + 1) * a₂ := Nat.mul_pos hMpos hp2
    exact Nat.eq_of_mul_eq_mul_left hMpos (by omega)
  · intro j hj
    obtain ⟨hjI, hjpos, hj1le⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hjI
    have hj1z : srsWidth (2 ^ e * m) (j + 1) = 0 := le_antisymm hj1le (hw_nonneg _)
    obtain ⟨a, ha, hMa, hall⟩ := (srsWidth_zero_iff e hm (by omega) (by omega)).mp hj1z
    have hMa_eq : 2 ^ (e + 1) * a = j + 1 := by
      by_contra hne
      have hjz := (srsWidth_zero_iff e hm hj1 (by omega)).mpr
        ⟨a, ha, by omega, fun x hx hax => by have := hall x hx hax; omega⟩
      omega
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩, by omega⟩

private lemma srs_up_transitions_card (e : ℕ) {m r : ℕ} (hm : Odd m)
    (hr_lt : r < 2 ^ (e + 1) * m) :
    ((Finset.Icc 1 (r - 1)).filter
      (fun j => srsWidth (2 ^ e * m) j ≤ 0 ∧ 0 < srsWidth (2 ^ e * m) (j + 1))).card =
      ((gapSet (2 ^ (e + 1)) m.divisors).filter (fun a => nextDiv m a ≤ r)).card := by
  have hM2 : 2 ≤ 2 ^ (e + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ e + 1)
  have hw_nonneg : ∀ j, 0 ≤ srsWidth (2 ^ e * m) j := fun j => by
    rw [srsWidth_two_pow_mul_eq_card e hm j]; exact Nat.cast_nonneg _
  refine (Finset.card_bij (fun a _ => nextDiv m a - 1) ?_ ?_ ?_).symm
  · intro a ha
    obtain ⟨ha_gap, hbr⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb_div, _, hMab, hb_min⟩ := nextDiv_spec ha_gap
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha_gap).1
    have hb3 : 3 ≤ nextDiv m a := by nlinarith
    have hsub1 : nextDiv m a - 1 + 1 = nextDiv m a := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have hlt_m := lt_of_le_of_lt (le_trans (Nat.sub_le (nextDiv m a) 1) hbr) hr_lt
      have hz := (srsWidth_zero_iff e hm (by omega) hlt_m).mpr
        ⟨a, ha_gap, by omega, fun x hx hax => by have := hb_min x hx hax; omega⟩
      omega
    · rw [hsub1, srsWidth_two_pow_mul_eq_card e hm (nextDiv m a)]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨nextDiv m a,
        Finset.mem_filter.mpr ⟨hb_div, le_rfl, by nlinarith⟩⟩)
  · intro a₁ ha₁ a₂ ha₂ heq
    have hg1 := (Finset.mem_filter.mp ha₁).1
    have hg2 := (Finset.mem_filter.mp ha₂).1
    have hp1 : 1 ≤ nextDiv m a₁ := Nat.pos_of_mem_divisors (nextDiv_spec hg1).1
    have hp2 : 1 ≤ nextDiv m a₂ := Nat.pos_of_mem_divisors (nextDiv_spec hg2).1
    have hbeq : nextDiv m a₁ = nextDiv m a₂ := by omega
    have hgd : gapDual m a₁ = gapDual m a₂ := by simp only [gapDual, hbeq]
    rw [← (gapDual_spec hm.pos hg1).2.2.1, ← (gapDual_spec hm.pos hg2).2.2.1, hgd]
  · intro j hj
    obtain ⟨hjI, hjle, hj1pos⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hjI
    have hjz : srsWidth (2 ^ e * m) j = 0 := le_antisymm hjle (hw_nonneg _)
    obtain ⟨a, ha, hMa, hall⟩ := (srsWidth_zero_iff e hm hj1 (by omega)).mp hjz
    obtain ⟨hb_div, hab, _, hb_min⟩ := nextDiv_spec ha
    have hj1_mem : j + 1 ∈ m.divisors := by
      by_contra hnot
      have hj1z := (srsWidth_zero_iff e hm (j := j + 1) (by omega) (by omega)).mpr
        ⟨a, ha, by omega, fun x hx hax => by
          have h := hall x hx hax
          by_cases heq : x = j + 1
          · exact absurd (heq ▸ hx) hnot
          · omega⟩
      exact absurd hj1z hj1pos.ne'
    have haj1 : a < j + 1 := by
      have : a ≤ 2 ^ (e + 1) * a := le_mul_of_one_le_left (Nat.zero_le a) (by omega)
      omega
    have hbeq : nextDiv m a = j + 1 :=
      le_antisymm (hb_min (j + 1) hj1_mem haj1) (by have := hall _ hb_div hab; omega)
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩, by omega⟩

/-- Self-contained equivalence between Pol's symmetric-representation part count `srsParts v`
(OEIS A237271) and Hoft's maximal `2`-dense divisor-block count `twoDenseBlocks v`. -/
theorem srsParts_eq_twoDenseBlocks (v : ℕ) (hv : 1 ≤ v) :
    srsParts v = twoDenseBlocks v := by
  obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hv
  have hMpos : 0 < 2 ^ (e + 1) := Nat.pow_pos (by omega)
  have hM2 : 2 ≤ 2 ^ (e + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ e + 1)
  set r := srsRowBound (2 ^ e * m)
  have hr1 : 1 ≤ r := srsRowBound_pos hv
  have h2v : 2 * (2 ^ e * m) = 2 ^ (e + 1) * m := by rw [pow_succ']; ring
  have hr_le : r * (r + 1) ≤ 2 ^ (e + 1) * m := h2v ▸ srsRowBound_spec.mp le_rfl
  have hr_gt : 2 ^ (e + 1) * m < (r + 1) * (r + 2) := by
    by_contra hle
    have h1 : (r + 1) * (r + 1 + 1) ≤ 2 * (2 ^ e * m) := by linarith
    have h2 : r + 1 ≤ r := srsRowBound_spec.mpr h1
    omega
  have hr_lt_Mm : r < 2 ^ (e + 1) * m := by
    have hMm_pos : 0 < 2 ^ (e + 1) * m := Nat.mul_pos hMpos hm.pos
    nlinarith
  have hw1 : 0 < srsWidth (2 ^ e * m) 1 := by
    rw [srsWidth_two_pow_mul_eq_card e hm 1]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,
      Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.pos.ne', le_rfl, by omega⟩⟩)
  set half := (List.range r).map (fun idx => srsWidth (2 ^ e * m) (idx + 1))
  have hlast : half.getLast? = some (srsWidth (2 ^ e * m) r) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr1
    simp only [half, hk, List.range_succ, List.map_append, List.map_singleton]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp only [List.getLast?_singleton]
  obtain ⟨hruns1, hruns2⟩ := countPosRuns_map_range (srsWidth (2 ^ e * m)) r hr1 hw1
  have hsrs : srsParts (2 ^ e * m) = 1 +
      ((Finset.Icc 1 (r - 1)).filter
        (fun j => srsWidth (2 ^ e * m) j ≤ 0 ∧ 0 < srsWidth (2 ^ e * m) (j + 1))).card +
      ((Finset.Icc 1 (r - 1)).filter
        (fun j => 0 < srsWidth (2 ^ e * m) j ∧ srsWidth (2 ^ e * m) (j + 1) ≤ 0)).card := by
    change countPosRuns (half ++ half.reverse) = _
    unfold countPosRuns at hruns1 ⊢
    rw [countPosRunsAux_append, hruns1, hlast, hruns2]
  rw [hsrs, srs_up_transitions_card e hm hr_lt_Mm, srs_down_transitions_card e hm hr_lt_Mm,
    twoDenseBlocks_two_pow_mul e hm,
    finsetBlocks_eq_one_add_card_gapSet (2 ^ (e + 1)) ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩]
  set G := gapSet (2 ^ (e + 1)) m.divisors
  have hbij_comp : (G.filter (fun a => nextDiv m a ≤ r)).card =
      (G.filter (fun a => r < 2 ^ (e + 1) * a)).card := by
    refine Finset.card_bij (fun a _ => gapDual m a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha_gap, hbr⟩ := Finset.mem_filter.mp ha
      obtain ⟨hgd, _, _, hm_gd⟩ := gapDual_spec hm.pos ha_gap
      have hgd_dvd : gapDual m a ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hgd).1
      refine Finset.mem_filter.mpr ⟨hgd, ?_⟩
      by_contra hle
      have hprod : 2 ^ (e + 1) * gapDual m a * nextDiv m a = 2 ^ (e + 1) * m := by
        rw [← hm_gd, mul_assoc, Nat.mul_div_cancel' hgd_dvd]
      have hle_rr : 2 ^ (e + 1) * gapDual m a * nextDiv m a ≤ r * r :=
        Nat.mul_le_mul (by omega) hbr
      nlinarith
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← (gapDual_spec hm.pos (Finset.mem_filter.mp ha₁).1).2.2.1,
        ← (gapDual_spec hm.pos (Finset.mem_filter.mp ha₂).1).2.2.1, heq]
    · intro b hb
      obtain ⟨hb_gap, hgt_b⟩ := Finset.mem_filter.mp hb
      obtain ⟨hgd, hnext_gd, hinv, _⟩ := gapDual_spec hm.pos hb_gap
      refine ⟨gapDual m b, Finset.mem_filter.mpr ⟨hgd, ?_⟩, hinv⟩
      rw [hnext_gd]
      have hb_dvd : b ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb_gap).1
      have hprod : 2 ^ (e + 1) * b * (m / b) = 2 ^ (e + 1) * m := by
        rw [mul_assoc, Nat.mul_div_cancel' hb_dvd]
      by_contra hgt
      have hne : 2 ^ (e + 1) * b ≠ m / b := by
        intro heq'
        have hodd_rhs : Odd (m / b) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hb_dvd)
        have hev_lhs : Even (2 ^ (e + 1) * b) := ⟨2 ^ e * b, by rw [pow_succ']; ring⟩
        exact (Nat.not_even_iff_odd.mpr hodd_rhs) (heq' ▸ hev_lhs)
      have hge : (r + 1) * (r + 2) ≤ 2 ^ (e + 1) * b * (m / b) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · exact Nat.mul_le_mul (by omega) (by omega)
        · calc
            (r + 1) * (r + 2) = (r + 2) * (r + 1) := mul_comm _ _
            _ ≤ 2 ^ (e + 1) * b * (m / b) := Nat.mul_le_mul (by omega) (by omega)
      omega
  rw [hbij_comp]
  have hnot : G.filter (fun a => r < 2 ^ (e + 1) * a) =
      G.filter (fun a => ¬ 2 ^ (e + 1) * a ≤ r) :=
    Finset.filter_congr (fun _ _ => by omega)
  have hsplit : (G.filter (fun a => 2 ^ (e + 1) * a ≤ r)).card +
      (G.filter (fun a => ¬ 2 ^ (e + 1) * a ≤ r)).card = G.card :=
    Finset.card_filter_add_card_filter_not (fun a => 2 ^ (e + 1) * a ≤ r)
  rw [hnot]
  omega

/-- Equivalence of the two definitions of `T(n, k)` in OEIS A400412: minimizing over positive
integers with `n` odd divisors and `k` maximal `2`-dense divisor blocks coincides identically with
minimizing over positive integers with `n` odd divisors and `k` parts in `SRS(v)`. -/
theorem T_eq_srs_sInf (n k : ℕ) :
    T n k = sInf {v : ℕ | 0 < v ∧ oddDivisorCount v = n ∧ srsParts v = k} := by
  unfold T
  congr 1
  ext v
  constructor
  · rintro ⟨hv, hn, hk⟩
    exact ⟨hv, hn, (srsParts_eq_twoDenseBlocks v hv).trans hk⟩
  · rintro ⟨hv, hn, hk⟩
    exact ⟨hv, hn, (srsParts_eq_twoDenseBlocks v hv).symm.trans hk⟩

/-! ## Section 4: Basic `T` API, Prime Rows, Columns 1--3, and Universal Column Non-Monotonicity -/

private def TSet (n k : ℕ) : Set ℕ :=
  {v : ℕ | 0 < v ∧ oddDivisorCount v = n ∧ twoDenseBlocks v = k}

private lemma T_eq_zero_of_empty {n k : ℕ} (h : TSet n k = ∅) : T n k = 0 := by
  change sInf (TSet n k) = 0
  rw [h, Nat.sInf_empty]

private lemma T_mem_of_nonempty {n k : ℕ} (h : (TSet n k).Nonempty) : T n k ∈ TSet n k :=
  Nat.sInf_mem h

private lemma T_le_of_mem {n k v : ℕ} (hv : v ∈ TSet n k) : T n k ≤ v :=
  Nat.sInf_le hv

private lemma T_pos_iff {n k : ℕ} : 0 < T n k ↔ (TSet n k).Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact absurd (T_eq_zero_of_empty hemp) hpos.ne'
  · intro hne
    exact (T_mem_of_nonempty hne).1

private lemma T_eq_iff {n k v : ℕ} (hv : v ∈ TSet n k) :
    T n k = v ↔ ∀ w ∈ TSet n k, v ≤ w := by
  constructor
  · rintro rfl w hw
    exact T_le_of_mem hw
  · intro hall
    exact le_antisymm (T_le_of_mem hv) (hall _ (T_mem_of_nonempty ⟨v, hv⟩))

private lemma finsetBlocks_prime_pow (M : ℕ) {q a : ℕ} (hq : q.Prime) :
    finsetBlocks M ((q ^ a).divisors) = if q ≤ M then 1 else a + 1 := by
  have hne : (q ^ a).divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero a hq.ne_zero)⟩
  rw [finsetBlocks_eq_one_add_card_gapSet M hne]
  have hdiv : (q ^ a).divisors = (Finset.range (a + 1)).image (fun i => q ^ i) := by
    ext x
    simp only [Nat.mem_divisors, pow_ne_zero a hq.ne_zero, ne_eq, not_false_eq_true, and_true,
      Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, Nat.dvd_prime_pow hq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  by_cases hqM : q ≤ M
  · rw [if_pos hqM]
    have hemp : gapSet M (q ^ a).divisors = ∅ := by
      ext x
      simp only [gapSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hx ⟨y, hy, hxy⟩ hall
      rw [hdiv] at hx hy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hij : i < j := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hxy
      have hi1_mem : q ^ (i + 1) ∈ (q ^ a).divisors := by
        rw [hdiv]
        have hja : j ≤ a := by have := Finset.mem_range.mp hj; omega
        exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hlt : q ^ i < q ^ (i + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
      have hgt := hall (q ^ (i + 1)) hi1_mem hlt
      have hle : q ^ (i + 1) ≤ M * q ^ i := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hqM
      omega
    rw [hemp, Finset.card_empty, add_zero]
  · rw [if_neg hqM]
    have hge : gapSet M (q ^ a).divisors = (Finset.range a).image (fun i => q ^ i) := by
      ext x
      simp only [gapSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx, ⟨y, hy, hxy⟩, _⟩
        rw [hdiv] at hx hy
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hij : i < j := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hxy
        have hja : j ≤ a := by have := Finset.mem_range.mp hj; omega
        exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hia : q ^ i ∈ (q ^ a).divisors := by
          rw [hdiv]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
        have hi1 : q ^ (i + 1) ∈ (q ^ a).divisors := by
          rw [hdiv]
          exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
        refine ⟨hia, ⟨q ^ (i + 1), hi1, Nat.pow_lt_pow_right hq.one_lt (by omega)⟩, ?_⟩
        intro z hz hlt
        rw [hdiv] at hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        have hij : i + 1 ≤ j := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
        calc
          M * q ^ i < q * q ^ i := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hq.pos)
          _ = q ^ (i + 1) := (pow_succ' q i).symm
          _ ≤ q ^ j := Nat.pow_le_pow_right hq.pos hij
    rw [hge, Finset.card_image_of_injective _ (Nat.pow_right_injective hq.two_le),
      Finset.card_range]
    omega

/-- Classification of odd integers with prime divisor count `p`: `m = q^(p - 1)` for an odd prime
`q`. -/
private lemma odd_divisors_card_eq_prime {m p : ℕ} (hm : Odd m) (hp : p.Prime)
    (hcard : m.divisors.card = p) : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ m = q ^ (p - 1) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hm1 : m ≠ 1 := by
    rintro rfl
    have := hp.two_le
    simp at hcard
    omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm1
  have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hm0⟩
  have hq3 : 3 ≤ q := by
    have hq2 := hq_prime.two_le
    have hne2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hq_dvd)
    omega
  have hprod : ∏ r ∈ m.primeFactors, (m.factorization r + 1) = p := by
    rw [← Nat.card_divisors hm0]
    exact hcard
  rw [← Finset.mul_prod_erase _ _ hq_mem] at hprod
  have hfq_pos : 1 ≤ m.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq_prime hm0 hq_dvd
  have hfq_eq : m.factorization q + 1 = p := by
    rcases (Nat.dvd_prime hp).mp ⟨_, hprod.symm⟩ with h1 | hp'
    · omega
    · exact hp'
  have hrest_one : ∏ r ∈ m.primeFactors.erase q, (m.factorization r + 1) = 1 := by
    have hp_pos : 0 < p := hp.pos
    rw [hfq_eq] at hprod
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
  have hpf_eq : m.primeFactors = {q} := by
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      by_contra hne
      have hrm : r ∈ m.primeFactors.erase q := Finset.mem_erase.mpr ⟨hne, hr⟩
      have hdvd_one : m.factorization r + 1 ∣ 1 :=
        hrest_one ▸ Finset.dvd_prod_of_mem (fun x => m.factorization x + 1) hrm
      have hfr_pos : 1 ≤ m.factorization r :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hm0
          (Nat.dvd_of_mem_primeFactors hr)
      have := Nat.le_of_dvd (by omega) hdvd_one
      omega
    · rintro rfl
      exact hq_mem
  refine ⟨q, hq_prime, hq3, ?_⟩
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  change (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m at hfac
  rw [hpf_eq, Finset.prod_singleton, show m.factorization q = p - 1 by omega] at hfac
  exact hfac.symm

private lemma odd_three : Odd (3 : ℕ) := ⟨1, by ring⟩

private lemma minOddWithDivisors_mem {n : ℕ} (hn : 1 ≤ n) :
    Odd (minOddWithDivisors n) ∧ (minOddWithDivisors n).divisors.card = n := by
  have hne : {m : ℕ | Odd m ∧ m.divisors.card = n}.Nonempty :=
    ⟨3 ^ (n - 1), Odd.pow odd_three, by
      rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 3), Finset.card_map, Finset.card_range]
      omega⟩
  exact Nat.sInf_mem hne

private lemma minOddWithDivisors_le {n m : ℕ} (hm : Odd m) (hc : m.divisors.card = n) :
    minOddWithDivisors n ≤ m :=
  Nat.sInf_le ⟨hm, hc⟩

/-- Domain vanishing (`k > n` and odd `n` with even `k`) and exact evaluation of all prime rows of
`T(n, k)`. -/
theorem vanishing_and_prime_rows :
    (∀ n k : ℕ, n < k → T n k = 0) ∧
    (∀ n k : ℕ, Odd n → Even k → T n k = 0) ∧
    (∀ p : ℕ, p.Prime →
      T p 1 = 2 * 3 ^ (p - 1) ∧ T p p = 3 ^ (p - 1) ∧
        ∀ k : ℕ, 1 < k → k < p → T p k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k hnk
    apply T_eq_zero_of_empty
    ext v
    simp only [TSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hn hk
    have := (twoDenseBlocks_pos_and_le_oddDivisorCount hv).2
    omega
  · intro n k hn hk
    apply T_eq_zero_of_empty
    ext v
    simp only [TSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hnv hkv
    have hodd := odd_twoDenseBlocks_of_odd_oddDivisorCount hv (hnv ▸ hn)
    rw [hkv] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) hk
  · intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    have h3p : Nat.Prime 3 := by norm_num
    have h3_odd : Odd (3 ^ (p - 1)) := Odd.pow odd_three
    have h3_card : (3 ^ (p - 1)).divisors.card = p := by
      rw [Nat.divisors_prime_pow h3p, Finset.card_map, Finset.card_range]
      omega
    have hmem1 : 2 * 3 ^ (p - 1) ∈ TSet p 1 := by
      have hv : 2 * 3 ^ (p - 1) = 2 ^ 1 * 3 ^ (p - 1) := by ring
      refine ⟨by positivity, ?_, ?_⟩
      · rw [hv, oddDivisorCount_two_pow_mul 1 h3_odd, h3_card]
      · rw [hv, twoDenseBlocks_two_pow_mul 1 h3_odd, finsetBlocks_prime_pow _ h3p]
        norm_num
    have hmemp : 3 ^ (p - 1) ∈ TSet p p := by
      have hv : 3 ^ (p - 1) = 2 ^ 0 * 3 ^ (p - 1) := by ring
      refine ⟨by positivity, ?_, ?_⟩
      · rw [hv, oddDivisorCount_two_pow_mul 0 h3_odd, h3_card]
      · rw [hv, twoDenseBlocks_two_pow_mul 0 h3_odd, finsetBlocks_prime_pow _ h3p]
        simp only [show ¬ (3 ≤ 2 ^ (0 + 1)) by norm_num, ↓reduceIte]
        omega
    refine ⟨(T_eq_iff hmem1).mpr ?_, (T_eq_iff hmemp).mpr ?_, ?_⟩
    · rintro w ⟨hw, hwn, hwk⟩
      obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
      rw [oddDivisorCount_two_pow_mul e hm] at hwn
      obtain ⟨q, hq, hq3, rfl⟩ := odd_divisors_card_eq_prime hm hp hwn
      rw [twoDenseBlocks_two_pow_mul e hm, finsetBlocks_prime_pow _ hq] at hwk
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, if_neg (by omega)] at hwk
        omega
      calc
        2 * 3 ^ (p - 1) ≤ 2 ^ e * 3 ^ (p - 1) :=
          Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) he1)
        _ ≤ 2 ^ e * q ^ (p - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq3 _)
    · rintro w ⟨hw, hwn, _⟩
      obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
      rw [oddDivisorCount_two_pow_mul e hm] at hwn
      obtain ⟨q, _, hq3, rfl⟩ := odd_divisors_card_eq_prime hm hp hwn
      calc
        3 ^ (p - 1) = 1 * 3 ^ (p - 1) := (one_mul _).symm
        _ ≤ 2 ^ e * q ^ (p - 1) :=
          Nat.mul_le_mul (Nat.one_le_pow e 2 (by omega)) (Nat.pow_le_pow_left hq3 _)
    · intro k hk1 hkp
      apply T_eq_zero_of_empty
      ext w
      simp only [TSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hwn hwk
      obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
      rw [oddDivisorCount_two_pow_mul e hm] at hwn
      obtain ⟨q, hq, _, rfl⟩ := odd_divisors_card_eq_prime hm hp hwn
      rw [twoDenseBlocks_two_pow_mul e hm, finsetBlocks_prime_pow _ hq] at hwk
      by_cases hle : q ≤ 2 ^ (e + 1)
      · rw [if_pos hle] at hwk; omega
      · rw [if_neg hle] at hwk; omega

/-- Multiplicative merging lemma for `M`-dense blocks: if `m > 0` has `1` `M`-dense divisor block
and the prime `q` satisfies `q ≤ M * m` and `Nat.Coprime m q`, then `m * q^a` also has `1`
`M`-dense divisor block. -/
private lemma finsetBlocks_mul_pow_eq_one {M q a : ℕ} (_hM : 1 ≤ M) (hq : q.Prime)
    {m : ℕ} (hm : 0 < m) (_hcop : Nat.Coprime m q)
    (h1 : finsetBlocks M m.divisors = 1) (hq_le : q ≤ M * m) :
    finsetBlocks M (m * q ^ a).divisors = 1 := by
  induction a with
  | zero => simpa using h1
  | succ a ih =>
    have hq_pos : 0 < q := hq.pos
    have hq_gt1 : 1 < q := hq.one_lt
    have hpos : 0 < m * q ^ (a + 1) := Nat.mul_pos hm (Nat.pow_pos hq_pos)
    have hne : (m * q ^ (a + 1)).divisors.Nonempty :=
      ⟨1, Nat.one_mem_divisors.mpr hpos.ne'⟩
    rw [finsetBlocks_eq_one_add_card_gapSet M hne]
    suffices hemp : gapSet M (m * q ^ (a + 1)).divisors = ∅ by
      rw [hemp, Finset.card_empty, add_zero]
    have hne_prev : (m * q ^ a).divisors.Nonempty :=
      ⟨1, Nat.one_mem_divisors.mpr (Nat.mul_pos hm (Nat.pow_pos (by omega))).ne'⟩
    rw [finsetBlocks_eq_one_add_card_gapSet M hne_prev] at ih
    have hemp_prev : gapSet M (m * q ^ a).divisors = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hne_m : m.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
    rw [finsetBlocks_eq_one_add_card_gapSet M hne_m] at h1
    have hemp_m : gapSet M m.divisors = ∅ := Finset.card_eq_zero.mp (by omega)
    ext x
    simp only [gapSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro hx ⟨_, _, hxy⟩ hall
    have hx_dvd : x ∣ m * q ^ (a + 1) := Nat.dvd_of_mem_divisors hx
    have hxy_bound : x < m * q ^ (a + 1) :=
      lt_of_lt_of_le hxy (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors ‹_›))
    by_cases hprev : x ∣ m * q ^ a
    · rcases lt_or_eq_of_le (Nat.le_of_dvd (Nat.mul_pos hm (Nat.pow_pos (by omega))) hprev)
        with hlt | rfl
      · have hx_in : x ∈ (m * q ^ a).divisors :=
          Nat.mem_divisors.mpr ⟨hprev, (Nat.mul_pos hm (Nat.pow_pos (by omega))).ne'⟩
        have hmqa_in : m * q ^ a ∈ (m * q ^ a).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_rfl, (Nat.mul_pos hm (Nat.pow_pos (by omega))).ne'⟩
        have hnot : x ∉ gapSet M (m * q ^ a).divisors := by simp [hemp_prev]
        rw [gapSet, Finset.mem_filter] at hnot
        have : ∃ z ∈ (m * q ^ a).divisors, x < z ∧ z ≤ M * x := by
          by_contra hno
          apply hnot
          exact ⟨hx_in, ⟨m * q ^ a, hmqa_in, hlt⟩,
            fun z hz hxz => Nat.lt_of_not_le (fun hle => hno ⟨z, hz, hxz, hle⟩)⟩
        rcases this with ⟨z, hz, hxz, hzM⟩
        have hz_big : z ∈ (m * q ^ (a + 1)).divisors := Nat.mem_divisors.mpr
          ⟨dvd_trans (Nat.dvd_of_mem_divisors hz) ⟨q, by rw [pow_succ]; ring⟩, hpos.ne'⟩
        have := hall z hz_big hxz
        omega
      · have hq_in : q ^ (a + 1) ∈ (m * q ^ (a + 1)).divisors :=
          Nat.mem_divisors.mpr ⟨⟨m, mul_comm _ _⟩, hpos.ne'⟩
        by_cases hgt : m * q ^ a < q ^ (a + 1)
        · have hle : q ^ (a + 1) ≤ M * (m * q ^ a) := by
            rw [pow_succ']
            calc
              q * q ^ a ≤ M * m * q ^ a := Nat.mul_le_mul_right _ hq_le
              _ = M * (m * q ^ a) := mul_assoc _ _ _
          have := hall (q ^ (a + 1)) hq_in hgt
          omega
        · have hm_gt1 : 1 < m := by
            by_contra hm1
            have hmeq : m = 1 := by omega
            rw [hmeq, one_mul, pow_succ'] at hgt
            have hpqa : 0 < q ^ a := Nat.pow_pos (by omega)
            nlinarith
          have hd_step : ∃ d ∈ m.divisors, m < d * q ∧ d * q ≤ M * m := by
            have hlow_ne : (m.divisors.filter (fun d => d * q ≤ m)).Nonempty :=
              ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne', by
                rw [one_mul]
                have hpqa : 0 < q ^ a := Nat.pow_pos (by omega)
                rw [pow_succ'] at hgt
                nlinarith⟩⟩
            set d₀ := (m.divisors.filter (fun d => d * q ≤ m)).max' hlow_ne
            have hd₀ := Finset.mem_filter.mp (Finset.max'_mem _ hlow_ne)
            have hd₀_lt : d₀ < m := by
              have hd₀_pos : 0 < d₀ := Nat.pos_of_mem_divisors hd₀.1
              have hd₀_q : d₀ * q ≤ m := hd₀.2
              nlinarith
            have hnot : d₀ ∉ gapSet M m.divisors := by simp [hemp_m]
            rw [gapSet, Finset.mem_filter] at hnot
            have : ∃ d ∈ m.divisors, d₀ < d ∧ d ≤ M * d₀ := by
              by_contra hno
              apply hnot
              exact ⟨hd₀.1, ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩, hd₀_lt⟩,
                fun d hd hdd => Nat.lt_of_not_le (fun hle => hno ⟨d, hd, hdd, hle⟩)⟩
            rcases this with ⟨d, hd, hd₀d, hdM⟩
            have hdq_gt : m < d * q := by
              by_contra hle
              have := Finset.le_max' (m.divisors.filter (fun d => d * q ≤ m)) d
                (Finset.mem_filter.mpr ⟨hd, by omega⟩)
              omega
            exact ⟨d, hd, hdq_gt,
              calc d * q ≤ (M * d₀) * q := Nat.mul_le_mul_right q hdM
                _ = M * (d₀ * q) := mul_assoc M d₀ q
                _ ≤ M * m := Nat.mul_le_mul_left M hd₀.2⟩
          rcases hd_step with ⟨d, hd, hd1, hd2⟩
          have hz_in : d * q ^ (a + 1) ∈ (m * q ^ (a + 1)).divisors :=
            Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) _, hpos.ne'⟩
          have hz_gt : m * q ^ a < d * q ^ (a + 1) := by
            rw [pow_succ', ← mul_assoc]
            exact Nat.mul_lt_mul_of_pos_right hd1 (Nat.pow_pos hq_pos)
          have hz_le : d * q ^ (a + 1) ≤ M * (m * q ^ a) := by
            rw [pow_succ', ← mul_assoc]
            exact le_trans (Nat.mul_le_mul_right _ hd2) (le_of_eq (mul_assoc _ _ _))
          have := hall (d * q ^ (a + 1)) hz_in hz_gt
          omega
    · have hqa1_dvd : q ^ (a + 1) ∣ x := by
        rcases Nat.dvd_mul.mp hx_dvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
        have hj_eq : j = a + 1 := by
          by_contra hne
          exact hprev (mul_dvd_mul hd₁ (Nat.pow_dvd_pow q (by omega)))
        rw [hj_eq]
        exact dvd_mul_left _ _
      obtain ⟨d, rfl⟩ := hqa1_dvd
      have hd_dvd : d ∣ m :=
        Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hq.pos) (by rwa [mul_comm m] at hx_dvd)
      have hd_lt : d < m := by
        have hpqa : 0 < q ^ (a + 1) := Nat.pow_pos hq.pos
        nlinarith
      have hnot : d ∉ gapSet M m.divisors := by simp [hemp_m]
      rw [gapSet, Finset.mem_filter] at hnot
      have : ∃ d' ∈ m.divisors, d < d' ∧ d' ≤ M * d := by
        by_contra hno
        apply hnot
        exact ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm.ne'⟩,
          ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩, hd_lt⟩,
          fun d' hd' hdd => Nat.lt_of_not_le (fun hle => hno ⟨d', hd', hdd, hle⟩)⟩
      rcases this with ⟨d', hd', hdd', hd'M⟩
      have hz_in : q ^ (a + 1) * d' ∈ (m * q ^ (a + 1)).divisors := Nat.mem_divisors.mpr
        ⟨by rw [mul_comm m]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd'), hpos.ne'⟩
      have hz_gt : q ^ (a + 1) * d < q ^ (a + 1) * d' :=
        Nat.mul_lt_mul_of_pos_left hdd' (Nat.pow_pos hq.pos)
      have hz_le : q ^ (a + 1) * d' ≤ M * (q ^ (a + 1) * d) := by nlinarith
      have := hall (q ^ (a + 1) * d') hz_in hz_gt
      omega

/-- Every odd prime factorization of `minOddWithDivisors n` uses an initial segment of the odd
primes with nonincreasing positive exponents. -/
private noncomputable def oddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

private lemma oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.prime_nth_prime (i + 1)

private lemma oddPrime_zero : oddPrime 0 = 3 := by
  unfold oddPrime
  exact Nat.nth_prime_one_eq_three

private lemma oddPrime_one : oddPrime 1 = 5 := by
  unfold oddPrime
  exact Nat.nth_prime_two_eq_five

private lemma oddPrime_strictMono : StrictMono oddPrime :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right h 1)

private lemma oddPrime_odd (i : ℕ) : Odd (oddPrime i) := by
  have hp := oddPrime_prime i
  have hge3 : 3 ≤ oddPrime i := by
    rw [← oddPrime_zero]
    exact (i.zero_le.eq_or_lt).elim (fun h => by rw [← h]) (fun h => (oddPrime_strictMono h).le)
  exact hp.odd_of_ne_two (by omega)

private lemma oddPrime_succ_lt_two_mul (i : ℕ) : oddPrime (i + 1) < 2 * oddPrime i := by
  have hpi := oddPrime_prime i
  obtain ⟨q, hqp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (oddPrime i) hpi.ne_zero
  have hne : q ≠ 2 * oddPrime i := by
    intro heq
    have hdvd : oddPrime i ∣ q := ⟨2, by linarith⟩
    rcases hqp.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd h1 hpi.one_lt.ne'
    · omega
  have hlt : q < 2 * oddPrime i := lt_of_le_of_ne hle hne
  have hle_q : oddPrime (i + 1) ≤ q := by
    obtain ⟨k, rfl⟩ : ∃ k, Nat.nth Nat.Prime k = q :=
      ⟨Nat.count Nat.Prime q, Nat.nth_count hqp⟩
    have hik : i + 1 < k :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hgt
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  exact lt_of_le_of_lt hle_q hlt

/-- For every odd prime `q` not among `{oddPrime 0, ..., oddPrime (r - 1)}`, `oddPrime r ≤ q`. -/
private lemma oddPrime_le_of_notMem {r q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hnot : ∀ i < r, q ≠ oddPrime i) : oddPrime r ≤ q := by
  have hk_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  set k := Nat.count Nat.Prime q
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, Nat.nth_prime_zero_eq_two] at hk_eq
    rw [← hk_eq] at hq_odd
    exact (Nat.not_even_iff_odd.mpr hq_odd) even_two
  have hkr : r + 1 ≤ k := by
    by_contra hlt
    have hi : k - 1 < r := by omega
    apply hnot (k - 1) hi
    unfold oddPrime
    rw [show k - 1 + 1 = k by omega, hk_eq]
  rw [← hk_eq]
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hkr

/-- Product `∏_{i < r} oddPrime i ^ (a i)`. -/
private noncomputable def oddPrimorialPow (r : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ i ∈ Finset.range r, oddPrime i ^ a i

private lemma oddPrimorialPow_odd (r : ℕ) (a : ℕ → ℕ) : Odd (oddPrimorialPow r a) := by
  unfold oddPrimorialPow
  induction r with
  | zero => exact odd_one
  | succ r ih =>
    rw [Finset.prod_range_succ]
    exact ih.mul (Odd.pow (oddPrime_odd r))

private lemma oddPrimorialPow_divisors_card (r : ℕ) (a : ℕ → ℕ) :
    (oddPrimorialPow r a).divisors.card = ∏ i ∈ Finset.range r, (a i + 1) := by
  unfold oddPrimorialPow
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hcop : Nat.Coprime (∏ i ∈ Finset.range r, oddPrime i ^ a i) (oddPrime r ^ a r) := by
      refine Nat.Coprime.prod_left (fun i hi => ?_)
      have hne : oddPrime i ≠ oddPrime r :=
        (oddPrime_strictMono (Finset.mem_range.mp hi)).ne
      exact ((Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime r)).mpr hne).pow _ _
    rw [hcop.card_divisors_mul, ih, Nat.divisors_prime_pow (oddPrime_prime r),
      Finset.card_map, Finset.card_range]

/-- Every `minOddWithDivisors n` equals `oddPrimorialPow r a` for some `r` and some nonincreasing
exponent sequence `a` with `1 ≤ a i` for `i < r`. -/
private lemma nat_prod_le_prod {α : Type*} {s : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma nat_prod_le_prod_of_subset {α : Type*} {s t : Finset α}
    {f : α → ℕ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical induction t using Finset.induction_on generalizing s with
  | empty =>
    rw [Finset.subset_empty.mp hst]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hft : ∀ x ∈ t, 1 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    by_cases has : a ∈ s
    · have hsub : s.erase a ⊆ t := fun x hx => by
        have h1 := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hst h1.2)).resolve_left h1.1
      rw [← Finset.mul_prod_erase s f has]
      exact Nat.mul_le_mul_left (f a) (ih hsub hft)
    · have hsub : s ⊆ t := fun x hx =>
        (Finset.mem_insert.mp (hst hx)).resolve_left (fun hxa => has (hxa ▸ hx))
      calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
        _ ≤ f a * ∏ x ∈ t, f x :=
          Nat.mul_le_mul (hf a (Finset.mem_insert_self a t)) (ih hsub hft)

private lemma minOddWithDivisors_eq_oddPrimorialPow {n : ℕ} (hn : 1 ≤ n) :
    ∃ (r : ℕ) (a : ℕ → ℕ),
      (∀ i < r, 1 ≤ a i) ∧
      (∀ i j, i ≤ j → j < r → a j ≤ a i) ∧
      minOddWithDivisors n = oddPrimorialPow r a := by
  obtain ⟨hm_odd, hm_card⟩ := minOddWithDivisors_mem hn
  set m := minOddWithDivisors n
  set r := m.primeFactors.card
  set ps := m.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = r := Finset.length_sort (· ≤ ·)
  have hps_pw : ps.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
      lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp (m.primeFactors.pairwise_sort (· ≤ ·)) i j hi hj hij)
        (List.pairwise_iff_getElem.mp (m.primeFactors.sort_nodup (· ≤ ·)) i j hi hj hij))
  have hps_mem : ∀ i (hi : i < ps.length), ps[i] ∈ m.primeFactors :=
    fun i hi => (m.primeFactors.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  let a : ℕ → ℕ := fun i => if hi : i < ps.length then m.factorization ps[i] else 0
  have ha_pos : ∀ i < r, 1 ≤ a i := by
    intro i hi
    have hi' : i < ps.length := hps_len ▸ hi
    simp only [a, dif_pos hi']
    have hmem := hps_mem i hi'
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hmem) hm_odd.pos.ne'
      (Nat.dvd_of_mem_primeFactors hmem)
  have hm_prod : (∏ i ∈ Finset.range r, ps.getD i 1 ^ a i) = m := by
    have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm_odd.pos.ne'
    rw [← hfac]
    refine Finset.prod_bij (fun i hi => ps[i]'(hps_len ▸ Finset.mem_range.mp hi))
      (fun i hi => hps_mem i (hps_len ▸ Finset.mem_range.mp hi)) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < ps.length := hps_len ▸ Finset.mem_range.mp hi₁
      have h2 : i₂ < ps.length := hps_len ▸ Finset.mem_range.mp hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | h | hgt
      · exact absurd heq (List.pairwise_iff_getElem.mp hps_pw i₁ i₂ h1 h2 hlt).ne
      · exact h
      · exact absurd heq.symm (List.pairwise_iff_getElem.mp hps_pw i₂ i₁ h2 h1 hgt).ne
    · intro p hp
      have hp_in : p ∈ ps := (m.primeFactors.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_in
      exact ⟨i, Finset.mem_range.mpr (hps_len ▸ hi), rfl⟩
    · intro i hi
      have hi' : i < ps.length := hps_len ▸ Finset.mem_range.mp hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        a, dif_pos hi']
  have hcard_a : (∏ i ∈ Finset.range r, (a i + 1)) = n := by
    rw [← hm_card, Nat.card_divisors hm_odd.pos.ne']
    change (∏ i ∈ Finset.range r, (a i + 1)) = ∏ p ∈ m.primeFactors, (m.factorization p + 1)
    refine Finset.prod_bij (fun i hi => ps[i]'(hps_len ▸ Finset.mem_range.mp hi))
      (fun i hi => hps_mem i (hps_len ▸ Finset.mem_range.mp hi)) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < ps.length := hps_len ▸ Finset.mem_range.mp hi₁
      have h2 : i₂ < ps.length := hps_len ▸ Finset.mem_range.mp hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | h | hgt
      · exact absurd heq (List.pairwise_iff_getElem.mp hps_pw i₁ i₂ h1 h2 hlt).ne
      · exact h
      · exact absurd heq.symm (List.pairwise_iff_getElem.mp hps_pw i₂ i₁ h2 h1 hgt).ne
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((m.primeFactors.mem_sort (· ≤ ·)).mpr hp)
      exact ⟨i, Finset.mem_range.mpr (hps_len ▸ hi), rfl⟩
    · intro i hi
      have hi' : i < ps.length := hps_len ▸ Finset.mem_range.mp hi
      simp only [a, dif_pos hi']
  have hops_le : ∀ i (hi : i < r), oddPrime i ≤ ps[i]'(hps_len ▸ hi) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hi' : i < ps.length := hps_len ▸ hi
      have hmem := hps_mem i hi'
      have hqp := Nat.prime_of_mem_primeFactors hmem
      have hqo := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
      apply oddPrime_le_of_notMem hqp hqo
      intro j hj
      have hj' : j < ps.length := by omega
      have hle_j : oddPrime j ≤ ps[j] := ih j hj (by omega)
      have hlt_ji : ps[j] < ps[i] := List.pairwise_iff_getElem.mp hps_pw j i hj' hi' hj
      omega
  have hm_eq : m = oddPrimorialPow r a := by
    apply le_antisymm
    · exact minOddWithDivisors_le (oddPrimorialPow_odd r a)
        ((oddPrimorialPow_divisors_card r a).trans hcard_a)
    · rw [← hm_prod]
      unfold oddPrimorialPow
      refine nat_prod_le_prod (fun i hi => ?_)
      have hir : i < r := Finset.mem_range.mp hi
      have hi' : i < ps.length := hps_len ▸ hir
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact Nat.pow_le_pow_left (hops_le i hir) (a i)
  refine ⟨r, a, ha_pos, ?_, hm_eq⟩
  intro i j hij hjr
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have ha_lt : a i < a j := by omega
    let b : ℕ → ℕ := fun t => if t = i then a j else if t = j then a i else a t
    have hcard_b : (oddPrimorialPow r b).divisors.card = n := by
      rw [oddPrimorialPow_divisors_card, ← hcard_a]
      have hi_mem : i ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hj_mem : j ∈ (Finset.range r).erase i :=
        Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_range.mpr hjr⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      symm
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hrest : ∏ x ∈ ((Finset.range r).erase i).erase j, (a x + 1) =
          ∏ x ∈ ((Finset.range r).erase i).erase j, (b x + 1) := by
        refine Finset.prod_congr rfl (fun x hx => ?_)
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [b, hxi, hxj]
      rw [hrest]
      simp only [b, ↓reduceIte, if_neg hlt.ne']
      ring
    have hlt_prod : oddPrimorialPow r b < oddPrimorialPow r a := by
      unfold oddPrimorialPow
      have hi_mem : i ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hj_mem : j ∈ (Finset.range r).erase i :=
        Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_range.mpr hjr⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      have hrest : ∏ x ∈ ((Finset.range r).erase i).erase j, oddPrime x ^ b x =
          ∏ x ∈ ((Finset.range r).erase i).erase j, oddPrime x ^ a x := by
        refine Finset.prod_congr rfl (fun x hx => ?_)
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [b, hxi, hxj]
      have hrpos : 0 < ∏ x ∈ ((Finset.range r).erase i).erase j, oddPrime x ^ a x :=
        Finset.prod_pos (fun x _ => Nat.pow_pos (oddPrime_prime x).pos)
      rw [hrest, ← mul_assoc, ← mul_assoc]
      refine Nat.mul_lt_mul_of_pos_right ?_ hrpos
      simp only [b, ↓reduceIte, if_neg hlt.ne']
      obtain ⟨d, hd_pos, hjd⟩ : ∃ d, 0 < d ∧ a j = a i + d := ⟨a j - a i, by omega, by omega⟩
      have hp_lt : oddPrime i ^ d < oddPrime j ^ d :=
        Nat.pow_lt_pow_left (oddPrime_strictMono hlt) hd_pos.ne'
      have hpos_ij : 0 < oddPrime i ^ a i * oddPrime j ^ a i :=
        Nat.mul_pos (Nat.pow_pos (oddPrime_prime i).pos) (Nat.pow_pos (oddPrime_prime j).pos)
      calc
        oddPrime i ^ a j * oddPrime j ^ a i
            = oddPrime i ^ d * (oddPrime i ^ a i * oddPrime j ^ a i) := by
              rw [hjd, pow_add]; ring
        _ < oddPrime j ^ d * (oddPrime i ^ a i * oddPrime j ^ a i) :=
              Nat.mul_lt_mul_of_pos_right hp_lt hpos_ij
        _ = oddPrime i ^ a i * oddPrime j ^ a j := by
              rw [hjd, pow_add]; ring
    have hle := minOddWithDivisors_le (oddPrimorialPow_odd r b) hcard_b
    omega

/-- Complete closed form and parity of columns `k = 1` and `k = 2`: `T(1, 1) = 1`,
`T(n, 1) = 2 * minOddWithDivisors n` (positive and even, matching OEIS A398694 = `2 * A038547`) for
all `n ≥ 2`, `T(2, 2) = 3`, and `T(n, 2)` is positive and even for every even `n ≥ 4` (and `0` for
all odd `n`). -/
theorem col1_and_col2_classification :
    T 1 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → T n 1 = 2 * minOddWithDivisors n ∧ 0 < T n 1 ∧ Even (T n 1)) ∧
    T 2 2 = 3 ∧
    (∀ n : ℕ, 4 ≤ n → Even n → 0 < T n 2 ∧ Even (T n 2)) := by
  have hT11 : T 1 1 = 1 := by
    have hmem : 1 ∈ TSet 1 1 := ⟨by omega,
      by rw [oddDivisorCount_odd odd_one]; simp,
      by simp [twoDenseBlocks, countTwoDenseBlocks]⟩
    exact (T_eq_iff hmem).mpr (fun w hw => hw.1)
  have hcol1_blocks : ∀ n : ℕ, 1 ≤ n → twoDenseBlocks (2 * minOddWithDivisors n) = 1 := by
    intro n hn
    obtain ⟨r, a, ha_pos, _, hmeq⟩ := minOddWithDivisors_eq_oddPrimorialPow hn
    have hv : 2 * minOddWithDivisors n = 2 ^ 1 * oddPrimorialPow r a := by rw [hmeq]; ring
    rw [hv, twoDenseBlocks_two_pow_mul 1 (oddPrimorialPow_odd r a)]
    change finsetBlocks 4 (oddPrimorialPow r a).divisors = 1
    have hstep : ∀ t ≤ r, finsetBlocks 4 (oddPrimorialPow t a).divisors = 1 := by
      intro t ht
      induction t with
      | zero => simp [oddPrimorialPow, finsetBlocks, countBlocks]
      | succ t iht =>
        unfold oddPrimorialPow
        rw [Finset.prod_range_succ]
        cases t with
        | zero =>
          simp only [Finset.prod_range_zero, one_mul, oddPrime_zero]
          rw [finsetBlocks_prime_pow 4 (by norm_num : Nat.Prime 3)]
          norm_num
        | succ t' =>
          have hcop : Nat.Coprime (oddPrimorialPow (t' + 1) a) (oddPrime (t' + 1)) := by
            refine Nat.Coprime.prod_left (fun i hi => ?_)
            exact ((Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime (t' + 1))).mpr
              (oddPrime_strictMono (Finset.mem_range.mp hi)).ne).pow_left _
          have hprev_ge : oddPrime t' ≤ oddPrimorialPow (t' + 1) a := by
            unfold oddPrimorialPow
            rw [Finset.prod_range_succ]
            have h1 : 1 ≤ ∏ i ∈ Finset.range t', oddPrime i ^ a i :=
              Finset.prod_pos (fun i _ => Nat.pow_pos (oddPrime_prime i).pos)
            have h2 : oddPrime t' ≤ oddPrime t' ^ a t' :=
              le_self_pow₀ (oddPrime_prime t').one_lt.le (by have := ha_pos t' (by omega); omega)
            nlinarith
          have hq_lt := oddPrime_succ_lt_two_mul t'
          exact finsetBlocks_mul_pow_eq_one (by omega) (oddPrime_prime (t' + 1))
            (oddPrimorialPow_odd (t' + 1) a).pos hcop (iht (by omega)) (by
              change oddPrime (t' + 1) ≤ 4 * oddPrimorialPow (t' + 1) a; omega)
    exact hstep r le_rfl
  have hcol1 : ∀ n : ℕ, 2 ≤ n → T n 1 = 2 * minOddWithDivisors n ∧ 0 < T n 1 ∧ Even (T n 1) := by
    intro n hn
    obtain ⟨hm_odd, hm_card⟩ := minOddWithDivisors_mem (by omega : 1 ≤ n)
    have hmem : 2 * minOddWithDivisors n ∈ TSet n 1 := by
      refine ⟨Nat.mul_pos (by omega) hm_odd.pos, ?_, hcol1_blocks n (by omega)⟩
      rw [show 2 * minOddWithDivisors n = 2 ^ 1 * minOddWithDivisors n by ring,
        oddDivisorCount_two_pow_mul 1 hm_odd, hm_card]
    have heq : T n 1 = 2 * minOddWithDivisors n := by
      refine (T_eq_iff hmem).mpr ?_
      rintro w ⟨hw, hwn, hwk⟩
      obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
      rw [oddDivisorCount_two_pow_mul e hm] at hwn
      have hm_le : minOddWithDivisors n ≤ m := minOddWithDivisors_le hm hwn
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez] at hwk
        rw [twoDenseBlocks_two_pow_mul 0 hm] at hwk
        change finsetBlocks 2 m.divisors = 1 at hwk
        rw [finsetBlocks_eq_one_add_card_gapSet 2 ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩] at hwk
        have hm_gt1 : 1 < m := by
          have hm_pos : 0 < m := hm.pos
          by_contra hm1
          have hmeq : m = 1 := by omega
          rw [hmeq, Nat.divisors_one, Finset.card_singleton] at hwn
          omega
        have h1_gap : 1 ∈ gapSet 2 m.divisors := by
          refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.pos.ne',
            ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.pos.ne'⟩, hm_gt1⟩, fun x hx h1x => ?_⟩
          have hx_odd : Odd x := hm.of_dvd_nat (Nat.dvd_of_mem_divisors hx)
          rcases hx_odd with ⟨t, rfl⟩
          omega
        have hpos_g : 1 ≤ (gapSet 2 m.divisors).card := Finset.card_pos.mpr ⟨1, h1_gap⟩
        omega
      calc
        2 * minOddWithDivisors n ≤ 2 ^ e * minOddWithDivisors n :=
          Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) he1)
        _ ≤ 2 ^ e * m := Nat.mul_le_mul_left _ hm_le
    exact ⟨heq, heq ▸ hmem.1, heq ▸ ⟨minOddWithDivisors n, two_mul _⟩⟩
  have hT22 : T 2 2 = 3 := (vanishing_and_prime_rows.2.2 2 Nat.prime_two).2.1
  have hcol2 : ∀ n : ℕ, 4 ≤ n → Even n → 0 < T n 2 ∧ Even (T n 2) := by
    intro n hn hev
    rcases hev with ⟨s, rfl⟩
    have hs2 : 2 ≤ s := by omega
    have h3s_odd : Odd (3 ^ (s - 1)) := Odd.pow odd_three
    obtain ⟨q, hqp, hq_gt, _⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (4 * 3 ^ (s - 1)) (by positivity)
    have hq_ge5 : 5 ≤ q := by
      have : 1 ≤ 3 ^ (s - 1) := Nat.one_le_pow _ 3 (by omega)
      omega
    have hq_odd : Odd q := hqp.odd_of_ne_two (by omega)
    have hcop : Nat.Coprime (3 ^ (s - 1)) q :=
      ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hqp).mpr (by omega)).pow_left _
    have hm_odd : Odd (3 ^ (s - 1) * q) := h3s_odd.mul hq_odd
    have hdiv_eq : (3 ^ (s - 1) * q).divisors =
        (3 ^ (s - 1)).divisors ∪ (3 ^ (s - 1)).divisors.image (fun d => q * d) := by
      ext x
      have h3ne : 3 ^ (s - 1) ≠ 0 := pow_ne_zero _ (by omega)
      simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors,
        mul_ne_zero h3ne hqp.ne_zero, h3ne, ne_eq, not_false_eq_true, and_true]
      constructor
      · intro hdvd
        rcases Nat.dvd_mul.mp hdvd with ⟨u, w, hu, hw, rfl⟩
        rcases (Nat.dvd_prime hqp).mp hw with rfl | rfl
        · exact Or.inl (by simpa using hu)
        · exact Or.inr ⟨u, hu, mul_comm w u⟩
      · rintro (hd | ⟨d, hd, rfl⟩)
        · exact dvd_mul_of_dvd_left hd q
        · rw [mul_comm]; exact Nat.mul_dvd_mul_right hd q
    have hcand : 2 * (3 ^ (s - 1) * q) ∈ TSet (s + s) 2 := by
      have hv : 2 * (3 ^ (s - 1) * q) = 2 ^ 1 * (3 ^ (s - 1) * q) := by ring
      refine ⟨by positivity, ?_, ?_⟩
      · rw [hv, oddDivisorCount_two_pow_mul 1 hm_odd, hcop.card_divisors_mul,
          Nat.divisors_prime_pow (by norm_num : Nat.Prime 3), Finset.card_map, Finset.card_range,
          Nat.Prime.divisors hqp, Finset.card_pair hqp.one_lt.ne]
        omega
      · rw [hv, twoDenseBlocks_two_pow_mul 1 hm_odd]
        change finsetBlocks 4 (3 ^ (s - 1) * q).divisors = 2
        rw [finsetBlocks_eq_one_add_card_gapSet 4 ⟨1, Nat.one_mem_divisors.mpr hm_odd.pos.ne'⟩]
        have hgs : gapSet 4 (3 ^ (s - 1) * q).divisors = {3 ^ (s - 1)} := by
          ext x
          simp only [gapSet, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, ⟨y, hy, hxy⟩, hall⟩
            rw [hdiv_eq] at hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp
                (Nat.dvd_of_mem_divisors hx1) with ⟨i, hi, rfl⟩
              by_contra hne
              have hilt : i + 1 ≤ s - 1 := by
                by_contra hge
                exact hne (by congr 1; omega)
              have hi1_in : 3 ^ (i + 1) ∈ (3 ^ (s - 1) * q).divisors :=
                Nat.mem_divisors.mpr
                  ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hilt) q, hm_odd.pos.ne'⟩
              have hgt := hall (3 ^ (i + 1)) hi1_in (Nat.pow_lt_pow_right (by omega) (by omega))
              rw [pow_succ'] at hgt
              omega
            · exfalso
              rcases Finset.mem_image.mp hx2 with ⟨d, hd, rfl⟩
              rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp
                (Nat.dvd_of_mem_divisors hd) with ⟨i, hi, rfl⟩
              have hilt : i + 1 ≤ s - 1 := by
                by_contra hge
                have hieq : i = s - 1 := by omega
                rw [hieq] at hxy
                have hyle := Nat.le_of_dvd hm_odd.pos (Nat.dvd_of_mem_divisors hy)
                linarith
              have hi1_in : q * 3 ^ (i + 1) ∈ (3 ^ (s - 1) * q).divisors := Nat.mem_divisors.mpr
                ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 hilt) q,
                  hm_odd.pos.ne'⟩
              have hlt : q * 3 ^ i < q * 3 ^ (i + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) hqp.pos
              have hgt := hall (q * 3 ^ (i + 1)) hi1_in hlt
              have hle4 : q * 3 ^ (i + 1) ≤ 4 * (q * 3 ^ i) := by
                rw [pow_succ', show q * (3 * 3 ^ i) = 3 * (q * 3 ^ i) by ring]; omega
              omega
          · rintro rfl
            have h1_in : 3 ^ (s - 1) ∈ (3 ^ (s - 1) * q).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hm_odd.pos.ne'⟩
            have hq_in : q ∈ (3 ^ (s - 1) * q).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hm_odd.pos.ne'⟩
            refine ⟨h1_in, ⟨q, hq_in, by omega⟩, fun z hz hlt => ?_⟩
            rw [hdiv_eq] at hz
            rcases Finset.mem_union.mp hz with hz1 | hz2
            · have := Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hz1)
              omega
            · rcases Finset.mem_image.mp hz2 with ⟨d, hd, rfl⟩
              have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
              nlinarith
        rw [hgs, Finset.card_singleton]
    have hpos : 0 < T (s + s) 2 := T_pos_iff.mpr ⟨_, hcand⟩
    refine ⟨hpos, ?_⟩
    have hTmem := T_mem_of_nonempty ⟨_, hcand⟩
    by_contra hnot_ev
    have hTodd : Odd (T (s + s) 2) := Nat.not_even_iff_odd.mp hnot_ev
    have hgt1 : 1 < T (s + s) 2 := by
      by_contra hle1
      have heq1 : T (s + s) 2 = 1 := by omega
      have h1 := hTmem.2.1
      rw [heq1, oddDivisorCount_odd odd_one, Nat.divisors_one, Finset.card_singleton] at h1
      omega
    have h1_gap : 1 ∈ gapSet 2 (T (s + s) 2).divisors := by
      refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hpos.ne',
        ⟨T (s + s) 2, Nat.mem_divisors.mpr ⟨dvd_rfl, hpos.ne'⟩, hgt1⟩, fun x hx h1x => ?_⟩
      rcases hTodd.of_dvd_nat (Nat.dvd_of_mem_divisors hx) with ⟨t, rfl⟩
      omega
    have hdual_gap : gapDual (T (s + s) 2) 1 ∈ gapSet 2 (T (s + s) 2).divisors :=
      (gapDual_spec hpos h1_gap).1
    have hne_dual : gapDual (T (s + s) 2) 1 ≠ 1 := by
      intro heq
      have hnext := (gapDual_spec hpos h1_gap).2.2.2
      rw [heq, Nat.div_one] at hnext
      obtain ⟨_, _, _, hmin⟩ := nextDiv_spec h1_gap
      have hcard_eq : (T (s + s) 2).divisors.card = s + s := by
        rw [← oddDivisorCount_odd hTodd, hTmem.2.1]
      have hsub : (T (s + s) 2).divisors ⊆ {1, T (s + s) 2} := by
        intro x hx
        have hx1 : 1 ≤ x := Nat.pos_of_mem_divisors hx
        have hxm : x ≤ T (s + s) 2 := Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hx)
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · simp
        · have hge_T : T (s + s) 2 ≤ x := hnext ▸ hmin x hx hgt
          simp [show x = T (s + s) 2 by omega]
      have hle2 : (T (s + s) 2).divisors.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    have hge2 : 2 ≤ (gapSet 2 (T (s + s) 2).divisors).card :=
      Finset.one_lt_card.mpr ⟨1, h1_gap, gapDual (T (s + s) 2) 1, hdual_gap, hne_dual.symm⟩
    have hblk := hTmem.2.2
    rw [twoDenseBlocks_eq_finsetBlocks,
      finsetBlocks_eq_one_add_card_gapSet 2 ⟨1, Nat.one_mem_divisors.mpr hpos.ne'⟩] at hblk
    omega
  exact ⟨hT11, hcol1, hT22, hcol2⟩

/-! ### Column 3: Universal Oddness and Exact Closed Form -/

/-- An odd integer `m` divisible by `3` has `twoDenseBlocks m = 3` iff its interior divisors
`[3, m / 3]` contain no strict `2`-gap (since `1` and `m / 3` are always strict `2`-gaps). -/
private lemma odd_blocks_eq_three_iff {m : ℕ} (hm : Odd m) (h3 : 3 ∣ m) (h9 : 9 ≤ m) :
    finsetBlocks 2 m.divisors = 3 ↔ gapSet 2 m.divisors = {1, m / 3} := by
  have h1_in : 1 ∈ gapSet 2 m.divisors := by
    refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.pos.ne',
      ⟨3, Nat.mem_divisors.mpr ⟨h3, hm.pos.ne'⟩, by omega⟩, fun x hx h1x => ?_⟩
    rcases hm.of_dvd_nat (Nat.dvd_of_mem_divisors hx) with ⟨t, rfl⟩
    omega
  have hnext1 : nextDiv m 1 = 3 := by
    obtain ⟨hb_div, h1b, _, hmin⟩ := nextDiv_spec h1_in
    refine le_antisymm (hmin 3 (Nat.mem_divisors.mpr ⟨h3, hm.pos.ne'⟩) (by omega)) ?_
    rcases hm.of_dvd_nat (Nat.dvd_of_mem_divisors hb_div) with ⟨t, ht⟩
    omega
  have hm3_in : m / 3 ∈ gapSet 2 m.divisors := by
    have hgd := (gapDual_spec hm.pos h1_in).1
    unfold gapDual at hgd
    rwa [hnext1] at hgd
  have hne : (1 : ℕ) ≠ m / 3 := by omega
  have hsub : ({1, m / 3} : Finset ℕ) ⊆ gapSet 2 m.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1_in
    · rw [Finset.mem_singleton.mp hx']; exact hm3_in
  rw [finsetBlocks_eq_one_add_card_gapSet 2 ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩]
  constructor
  · intro hcard
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)).symm
  · intro heq
    rw [heq, Finset.card_pair hne]

/-- Multiplying an odd `m` (with `3 ∣ m`, `9 ≤ m`, and `finsetBlocks 2 m.divisors = 3`) by a
coprime odd prime power `q^c` preserves `finsetBlocks 2 = 3` whenever `9 * q ≤ 2 * m`. -/
private lemma odd_blocks_three_mul_prime_pow {m q c : ℕ} (hm : Odd m) (h3 : 3 ∣ m) (h9 : 9 ≤ m)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcop : Nat.Coprime m q)
    (hm3 : finsetBlocks 2 m.divisors = 3) (hq_le : 9 * q ≤ 2 * m) :
    finsetBlocks 2 (m * q ^ c).divisors = 3 := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  induction c with
  | zero => simpa using hm3
  | succ c ih =>
    set M' := m * q ^ c
    have hM'_odd : Odd M' := hm.mul (Odd.pow hq_odd)
    have h3M' : 3 ∣ M' := dvd_mul_of_dvd_left h3 _
    have hqc_pos : 1 ≤ q ^ c := Nat.one_le_pow c q hq.pos
    have h9M' : 9 ≤ M' := le_trans h9 (le_mul_of_one_le_right hm.pos.le hqc_pos)
    have h9qM' : 9 * q ≤ 2 * M' :=
      le_trans hq_le (Nat.mul_le_mul_left 2 (le_mul_of_one_le_right hm.pos.le hqc_pos))
    have hgs_prev : gapSet 2 M'.divisors = {1, M' / 3} :=
      (odd_blocks_eq_three_iff hM'_odd h3M' h9M').mp ih
    have hgs_m : gapSet 2 m.divisors = {1, m / 3} :=
      (odd_blocks_eq_three_iff hm h3 h9).mp hm3
    have hnew_eq : m * q ^ (c + 1) = M' * q := by simp only [M', pow_succ]; ring
    rw [hnew_eq]
    have hnew_odd : Odd (M' * q) := hM'_odd.mul hq_odd
    have h3new : 3 ∣ M' * q := dvd_mul_of_dvd_left h3M' q
    have h9new : 9 ≤ M' * q := le_trans h9M' (le_mul_of_one_le_right hM'_odd.pos.le hq.pos)
    have hno_gap_step : ∀ {N B : ℕ}, Odd N → 3 ∣ N → gapSet 2 N.divisors = {1, N / 3} →
        3 * q ≤ B → B ≤ N →
        ∃ d ∈ N.divisors, B < d * q ∧ d * q ≤ 2 * B := by
      intro N B hN h3N hgsN h3qB hBN
      have h3_in : 3 ∈ N.divisors.filter (fun d => d * q ≤ B) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3N, hN.pos.ne'⟩, h3qB⟩
      set d₀ := (N.divisors.filter (fun d => d * q ≤ B)).max' ⟨3, h3_in⟩
      have hd₀ := Finset.mem_filter.mp (Finset.max'_mem _ ⟨3, h3_in⟩)
      have hd₀_ge3 : 3 ≤ d₀ := Finset.le_max' _ 3 h3_in
      have h3N_eq : 3 * (N / 3) = N := Nat.mul_div_cancel' h3N
      have hd₀_lt : d₀ < N / 3 := by
        have h1 : 5 * d₀ ≤ d₀ * q := by rw [mul_comm d₀ q]; exact Nat.mul_le_mul_right d₀ hq5
        have h2 : d₀ * q ≤ B := hd₀.2
        omega
      have hd₀_ngap : d₀ ∉ gapSet 2 N.divisors := by
        rw [hgsN]; simp [show d₀ ≠ 1 by omega, show d₀ ≠ N / 3 by omega]
      rw [gapSet, Finset.mem_filter] at hd₀_ngap
      have : ∃ d ∈ N.divisors, d₀ < d ∧ d ≤ 2 * d₀ := by
        by_contra hno
        apply hd₀_ngap
        exact ⟨hd₀.1, ⟨N, Nat.mem_divisors.mpr ⟨dvd_rfl, hN.pos.ne'⟩, by omega⟩,
          fun d hd hdd => Nat.lt_of_not_le (fun hle => hno ⟨d, hd, hdd, hle⟩)⟩
      rcases this with ⟨d, hd, _, hd2⟩
      have hdq_gt : B < d * q := by
        by_contra hle
        have := Finset.le_max' (N.divisors.filter (fun d => d * q ≤ B)) d
          (Finset.mem_filter.mpr ⟨hd, by omega⟩)
        omega
      have hdq_le : d * q ≤ 2 * B :=
        calc d * q ≤ (2 * d₀) * q := Nat.mul_le_mul_right q hd2
          _ = 2 * (d₀ * q) := mul_assoc 2 d₀ q
          _ ≤ 2 * B := Nat.mul_le_mul_left 2 hd₀.2
      exact ⟨d, hd, hdq_gt, hdq_le⟩
    rw [odd_blocks_eq_three_iff hnew_odd h3new h9new]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
      have hx_dvd : x ∣ M' * q := Nat.dvd_of_mem_divisors hx_div
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hprev : x ∣ M'
      · have hx_lt_M' : x ≤ M' := Nat.le_of_dvd hM'_odd.pos hprev
        by_cases hx_ge : M' / 3 ≤ x
        · rcases eq_or_lt_of_le hx_ge with rfl | hgt
          · have h3q_in : 3 * q ∈ (M' * q).divisors :=
              Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul h3M' dvd_rfl, hnew_odd.pos.ne'⟩
            have h3_mul : 3 * (M' / 3) = M' := Nat.mul_div_cancel' h3M'
            by_cases hlt3q : M' / 3 < 3 * q
            · have := hall (3 * q) h3q_in hlt3q
              omega
            · rcases hno_gap_step hM'_odd h3M' hgs_prev (by omega) (Nat.div_le_self M' 3) with
                ⟨d, hd, hdq_gt, hdq_le⟩
              have hdq_in : d * q ∈ (M' * q).divisors :=
                Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) q,
                  hnew_odd.pos.ne'⟩
              have := hall (d * q) hdq_in hdq_gt
              omega
          · have hx_eq_M' : x = M' := by
              obtain ⟨k, hk⟩ := hprev
              have hk_pos : 0 < k := by
                by_contra hz; simp [show k = 0 by omega] at hk; omega
              have hk_odd : Odd k := hM'_odd.of_dvd_nat ⟨x, by linarith⟩
              have hk_lt3 : k < 3 := by
                have h3_mul : 3 * (M' / 3) = M' := Nat.mul_div_cancel' h3M'
                by_contra hk3
                have : 3 * x ≤ x * k := by rw [mul_comm]; exact Nat.mul_le_mul_left x (by omega)
                omega
              rcases hk_odd with ⟨t, rfl⟩
              have ht0 : t = 0 := by omega
              rw [ht0] at hk
              linarith
            rw [hx_eq_M'] at hall
            have h3_mul : 3 * (M' / 3) = M' := Nat.mul_div_cancel' h3M'
            rcases hno_gap_step hM'_odd h3M' hgs_prev (by omega) le_rfl with
              ⟨d, hd, hdq_gt, hdq_le⟩
            have hdq_in : d * q ∈ (M' * q).divisors :=
              Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) q,
                hnew_odd.pos.ne'⟩
            have := hall (d * q) hdq_in hdq_gt
            omega
        · have hx_ngap : x ∉ gapSet 2 M'.divisors := by
            rw [hgs_prev]; simp [hnot.1, show x ≠ M' / 3 by omega]
          rw [gapSet, Finset.mem_filter] at hx_ngap
          have : ∃ d ∈ M'.divisors, x < d ∧ d ≤ 2 * x := by
            by_contra hno
            apply hx_ngap
            exact ⟨Nat.mem_divisors.mpr ⟨hprev, hM'_odd.pos.ne'⟩,
              ⟨M', Nat.mem_divisors.mpr ⟨dvd_rfl, hM'_odd.pos.ne'⟩, by omega⟩,
              fun d hd hxd => Nat.lt_of_not_le (fun hle => hno ⟨d, hd, hxd, hle⟩)⟩
          rcases this with ⟨d, hd, hxd, hd2⟩
          have hd_in : d ∈ (M' * q).divisors :=
            Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) q,
              hnew_odd.pos.ne'⟩
          have := hall d hd_in hxd
          omega
      · have hqc1_dvd : q ^ (c + 1) ∣ x := by
          have hcop_x : Nat.Coprime (q ^ (c + 1)) m := hcop.symm.pow_left (c + 1)
          have hxm : x ∣ m * q ^ (c + 1) := by rwa [hnew_eq]
          rcases Nat.dvd_mul.mp hxm with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
          obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
          have hj_eq : j = c + 1 := by
            by_contra hne
            exact hprev (Nat.mul_dvd_mul hd₁ (Nat.pow_dvd_pow q (by omega)))
          rw [hj_eq]
          exact dvd_mul_left _ _
        obtain ⟨d, rfl⟩ := hqc1_dvd
        have hd_dvd : d ∣ m := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hq.pos)
          (by rw [mul_comm (q ^ (c + 1)) m, hnew_eq]; exact hx_dvd)
        have hd_le : d ≤ m := Nat.le_of_dvd hm.pos hd_dvd
        have hd_ne_m : d ≠ m := by
          intro hdm
          rw [hdm] at hxy
          have hyle := Nat.le_of_dvd hnew_odd.pos (Nat.dvd_of_mem_divisors hy_div)
          have heq_top : q ^ (c + 1) * m = M' * q := by rw [mul_comm, hnew_eq]
          omega
        have hd_ne_m3 : d ≠ m / 3 := by
          rintro rfl
          apply hnot.2
          have h1 : 3 * (q ^ (c + 1) * (m / 3)) = M' * q := by
            rw [← hnew_eq]
            calc 3 * (q ^ (c + 1) * (m / 3)) = (3 * (m / 3)) * q ^ (c + 1) := by ring
              _ = m * q ^ (c + 1) := by rw [Nat.mul_div_cancel' h3]
          omega
        by_cases hd1 : d = 1
        · rw [hd1, mul_one] at hall
          have hq_mul : q ^ (c + 1) = q ^ c * q := pow_succ q c
          have h3_mul : 3 * (m / 3) = m := Nat.mul_div_cancel' h3
          have hgt_dual : q ^ (c + 1) < M' * q := by
            have : 1 < m := by omega
            rw [← hnew_eq]
            nlinarith [Nat.pow_pos hq.pos (n := c + 1)]
          by_cases hle_3 : 3 * q ^ c < q ^ (c + 1)
          · have hlow_ne : (m.divisors.filter (fun u => u < q)).Nonempty :=
              ⟨3, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3, hm.pos.ne'⟩, by omega⟩⟩
            set u₀ := (m.divisors.filter (fun u => u < q)).max' hlow_ne
            have hu₀ := Finset.mem_filter.mp (Finset.max'_mem _ hlow_ne)
            have hu₀_ge3 : 3 ≤ u₀ := Finset.le_max' _ 3
              (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3, hm.pos.ne'⟩, by omega⟩)
            have : ∃ u ∈ m.divisors, q < u ∧ u ≤ 2 * q := by
              by_cases hu₀_lt : u₀ < m / 3
              · have hng : u₀ ∉ gapSet 2 m.divisors := by
                  rw [hgs_m]; simp [show u₀ ≠ 1 by omega, show u₀ ≠ m / 3 by omega]
                rw [gapSet, Finset.mem_filter] at hng
                have : ∃ u ∈ m.divisors, u₀ < u ∧ u ≤ 2 * u₀ := by
                  by_contra hno
                  apply hng
                  exact ⟨hu₀.1, ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.pos.ne'⟩, by omega⟩,
                    fun u hu huu => Nat.lt_of_not_le (fun hle => hno ⟨u, hu, huu, hle⟩)⟩
                rcases this with ⟨u, hu, hu₀u, hu2⟩
                have hu_ge : q ≤ u := by
                  by_contra hlt
                  have := Finset.le_max' (m.divisors.filter (fun u => u < q)) u
                    (Finset.mem_filter.mpr ⟨hu, by omega⟩)
                  omega
                have hu_ne : u ≠ q := by
                  intro huq
                  exact (hq.coprime_iff_not_dvd.mp hcop.symm) (huq ▸ Nat.dvd_of_mem_divisors hu)
                exact ⟨u, hu, by omega, by omega⟩
              · have : m / 3 ≤ u₀ := by omega
                omega
            rcases this with ⟨u, hu, hu1, hu2⟩
            have hz_in : u * q ^ c ∈ (M' * q).divisors := Nat.mem_divisors.mpr
              ⟨dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hu) _) q,
                hnew_odd.pos.ne'⟩
            have hz_gt : q ^ (c + 1) < u * q ^ c := by
              rw [pow_succ']
              exact Nat.mul_lt_mul_of_pos_right hu1 (Nat.pow_pos hq.pos)
            have hz_le : u * q ^ c ≤ 2 * q ^ (c + 1) := by
              rw [pow_succ']
              calc
                u * q ^ c ≤ 2 * q * q ^ c := Nat.mul_le_mul_right _ hu2
                _ = 2 * (q * q ^ c) := mul_assoc _ _ _
            have := hall (u * q ^ c) hz_in hz_gt
            omega
          · have hq_le3 : q ≤ 3 := by
              by_contra hgt3
              exact hle_3 (by
                rw [pow_succ']
                exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hq.pos))
            omega
        · have hd_ngap : d ∉ gapSet 2 m.divisors := by
            rw [hgs_m]; simp [hd1, hd_ne_m3]
          rw [gapSet, Finset.mem_filter] at hd_ngap
          have : ∃ d' ∈ m.divisors, d < d' ∧ d' ≤ 2 * d := by
            by_contra hno
            apply hd_ngap
            exact ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm.pos.ne'⟩,
              ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.pos.ne'⟩, by omega⟩,
              fun d' hd' hdd => Nat.lt_of_not_le (fun hle => hno ⟨d', hd', hdd, hle⟩)⟩
          rcases this with ⟨d', hd', hdd', hd'2⟩
          have hz_in : q ^ (c + 1) * d' ∈ (M' * q).divisors := Nat.mem_divisors.mpr
            ⟨by rw [← hnew_eq, mul_comm m]
                exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hd'), hnew_odd.pos.ne'⟩
          have hz_gt : q ^ (c + 1) * d < q ^ (c + 1) * d' :=
            Nat.mul_lt_mul_of_pos_left hdd' (Nat.pow_pos hq.pos)
          have := hall (q ^ (c + 1) * d') hz_in hz_gt
          nlinarith
    · intro x hx
      have h1_in : 1 ∈ gapSet 2 (M' * q).divisors := by
        refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hnew_odd.pos.ne',
          ⟨3, Nat.mem_divisors.mpr ⟨h3new, hnew_odd.pos.ne'⟩, by omega⟩, fun z hz h1z => ?_⟩
        rcases hnew_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩
        omega
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1_in
      · rw [Finset.mem_singleton.mp hx']
        have hnext1 : nextDiv (M' * q) 1 = 3 := by
          obtain ⟨hb_div, h1b, _, hmin⟩ := nextDiv_spec h1_in
          refine le_antisymm (hmin 3 (Nat.mem_divisors.mpr ⟨h3new, hnew_odd.pos.ne'⟩) (by omega)) ?_
          rcases hnew_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hb_div) with ⟨t, ht⟩
          omega
        have hgd := (gapDual_spec hnew_odd.pos h1_in).1
        unfold gapDual at hgd
        rwa [hnext1] at hgd

/-- Base case `r = 2` for column 3: `finsetBlocks 2 (3^a * 5^b).divisors = 3` whenever
`1 ≤ b ≤ a`. -/
private lemma blocks_three_pow_mul_five_pow {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    finsetBlocks 2 (3 ^ a * 5 ^ b).divisors = 3 := by
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 3 5 := by norm_num
  have hbase15 : finsetBlocks 2 (15 : ℕ).divisors = 3 := by
    have hm : Odd (15 : ℕ) := ⟨7, by ring⟩
    rw [odd_blocks_eq_three_iff hm (by norm_num) (by norm_num)]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
      have hle : x ≤ 15 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx_div)
      have hyle : y ≤ 15 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hy_div)
      have h3_in : (3 : ℕ) ∈ (15 : ℕ).divisors := by norm_num
      have h5_in : (5 : ℕ) ∈ (15 : ℕ).divisors := by norm_num
      by_cases hx3 : x = 3
      · subst hx3; have := hall 5 h5_in (by omega); omega
      · have hodd_x : Odd x := hm.of_dvd_nat (Nat.dvd_of_mem_divisors hx_div)
        have hdvd_x : x ∣ 15 := Nat.dvd_of_mem_divisors hx_div
        have : x = 1 ∨ x = 5 := by
          rcases Nat.dvd_mul.mp (show x ∣ 3 * 5 from hdvd_x) with ⟨u, w, hu, hw, rfl⟩
          rcases (Nat.dvd_prime h3p).mp hu with rfl | rfl <;>
          rcases (Nat.dvd_prime h5p).mp hw with rfl | rfl <;> omega
        rcases this with rfl | rfl <;> simp
    · intro x hx
      have h1 : (1 : ℕ) ∈ gapSet 2 (15 : ℕ).divisors := by
        refine Finset.mem_filter.mpr ⟨by norm_num, ⟨3, by norm_num, by omega⟩, fun z hz h1z => ?_⟩
        rcases (Odd.of_dvd_nat ⟨7, by ring⟩ (Nat.dvd_of_mem_divisors hz)) with ⟨t, rfl⟩
        omega
      have h5 : (5 : ℕ) ∈ gapSet 2 (15 : ℕ).divisors := by
        refine Finset.mem_filter.mpr ⟨by norm_num, ⟨15, by norm_num, by omega⟩, fun z hz h5z => ?_⟩
        rcases Nat.dvd_mul.mp (show z ∣ 3 * 5 from Nat.dvd_of_mem_divisors hz) with
          ⟨u, w, hu, hw, rfl⟩
        rcases (Nat.dvd_prime h3p).mp hu with rfl | rfl <;>
        rcases (Nat.dvd_prime h5p).mp hw with rfl | rfl <;> omega
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · have hxeq : x = 5 := by simpa using hx'
        exact hxeq ▸ h5
  have h3a_5 : ∀ k : ℕ, 1 ≤ k → finsetBlocks 2 (3 ^ k * 5).divisors = 3 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d with
    | zero => simpa using hbase15
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        change finsetBlocks 2 (45 : ℕ).divisors = 3
        have hm45 : Odd (45 : ℕ) := ⟨22, by ring⟩
        rw [odd_blocks_eq_three_iff hm45 (by norm_num) (by norm_num)]
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
          have hdvd := Nat.dvd_of_mem_divisors hx_div
          have hlt45 : x < 45 := lt_of_lt_of_le hxy
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hy_div))
          have h5_in : (5 : ℕ) ∈ (45 : ℕ).divisors := by norm_num
          have h9_in : (9 : ℕ) ∈ (45 : ℕ).divisors := by norm_num
          have h15_in : (15 : ℕ) ∈ (45 : ℕ).divisors := by norm_num
          by_cases hx1 : x = 1
          · simp [hx1]
          · by_cases hx15 : x = 15
            · simp [hx15]
            · exfalso
              have hx_cases : x = 3 ∨ x = 5 ∨ x = 9 := by
                rcases Nat.dvd_mul.mp (show x ∣ 3 ^ 2 * 5 from hdvd) with ⟨u, w, hu, hw, rfl⟩
                obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow h3p).mp hu
                rcases (Nat.dvd_prime h5p).mp hw with rfl | rfl <;>
                interval_cases i <;> omega
              rcases hx_cases with rfl | rfl | rfl
              · have := hall 5 h5_in (by omega); omega
              · have := hall 9 h9_in (by omega); omega
              · have := hall 15 h15_in (by omega); omega
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · refine Finset.mem_filter.mpr ⟨by norm_num, ⟨3, by norm_num, by omega⟩,
              fun z hz h1z => ?_⟩
            rcases hm45.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩
            omega
          · have hxeq : x = 15 := by simpa using hx'
            subst hxeq
            refine Finset.mem_filter.mpr ⟨by norm_num, ⟨45, by norm_num, by omega⟩,
              fun z hz h15z => ?_⟩
            have hdvd := Nat.dvd_of_mem_divisors hz
            obtain ⟨k, hk⟩ := hdvd
            have hkpos : 1 ≤ k := by
              by_contra hz0; simp [show k = 0 by omega] at hk
            have hklt3 : k < 3 := by nlinarith
            have hk1 : k = 1 := by
              have : k ≠ 2 := fun h2 => by rw [h2] at hk; omega
              omega
            rw [hk1, mul_one] at hk
            omega
      · have ih' := ih (by omega)
        have hm : Odd (3 ^ (d + 1) * 5 ^ (b - 1 + 1)) :=
          (Odd.pow odd_three).mul (Odd.pow ⟨2, by ring⟩)
        clear hm
        have hm_prev : Odd (3 ^ (d + 1) * 5) := (Odd.pow odd_three).mul ⟨2, by ring⟩
        have h3_prev : 3 ∣ 3 ^ (d + 1) * 5 := dvd_mul_of_dvd_left ⟨3 ^ d, by rw [pow_succ']⟩ 5
        have h3d1 : 9 ≤ 3 ^ (d + 1) :=
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hgs_prev := (odd_blocks_eq_three_iff hm_prev h3_prev (by omega)).mp ih'
        have hm_cur : Odd (3 ^ (d + 1 + 1) * 5) := (Odd.pow odd_three).mul ⟨2, by ring⟩
        have h3_cur : 3 ∣ 3 ^ (d + 1 + 1) * 5 :=
          dvd_mul_of_dvd_left ⟨3 ^ (d + 1), by rw [pow_succ']⟩ 5
        rw [odd_blocks_eq_three_iff hm_cur h3_cur (by rw [pow_succ']; omega)]
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
          have hdiv_split : x ∣ 3 ^ (d + 1 + 1) * 5 := Nat.dvd_of_mem_divisors hx_div
          rcases Nat.dvd_mul.mp hdiv_split with ⟨u, w, hu, hw, rfl⟩
          obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow h3p).mp hu
          rcases (Nat.dvd_prime h5p).mp hw with rfl | rfl
          · rw [mul_one] at hall ⊢
            by_cases hi0 : i = 0
            · simp [hi0]
            · exfalso
              have hz_in : 3 ^ (i - 1) * 5 ∈ (3 ^ (d + 1 + 1) * 5).divisors :=
                Nat.mem_divisors.mpr
                  ⟨Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega)) 5, hm_cur.pos.ne'⟩
              have hpow : 3 ^ i = 3 * 3 ^ (i - 1) := by
                conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
              have hp : 0 < 3 ^ (i - 1) := Nat.pow_pos (by omega)
              have := hall (3 ^ (i - 1) * 5) hz_in (by linarith)
              linarith
          · by_cases hi_top : i = d + 1
            · rw [hi_top]
              have htop : 3 ^ (d + 1 + 1) * 5 / 3 = 3 ^ (d + 1) * 5 := by
                rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
              simp [htop]
            · by_cases hi_all : i = d + 1 + 1
              · exfalso
                rw [hi_all] at hxy
                have := Nat.le_of_dvd hm_cur.pos (Nat.dvd_of_mem_divisors hy_div)
                omega
              · exfalso
                have hz_in : 3 ^ (i + 2) ∈ (3 ^ (d + 1 + 1) * 5).divisors :=
                  Nat.mem_divisors.mpr
                    ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) 5, hm_cur.pos.ne'⟩
                have hpow : 3 ^ (i + 2) = 9 * 3 ^ i := by rw [pow_add]; ring
                have hp : 0 < 3 ^ i := Nat.pow_pos (by omega)
                have := hall (3 ^ (i + 2)) hz_in (by linarith)
                linarith
        · intro x hx
          have h1 : 1 ∈ gapSet 2 (3 ^ (d + 1 + 1) * 5).divisors := by
            refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm_cur.pos.ne',
              ⟨3, Nat.mem_divisors.mpr ⟨h3_cur, hm_cur.pos.ne'⟩, by omega⟩, fun z hz h1z => ?_⟩
            rcases hm_cur.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩
            omega
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · rw [Finset.mem_singleton.mp hx']
            have hnext1 : nextDiv (3 ^ (d + 1 + 1) * 5) 1 = 3 := by
              obtain ⟨hb_div, h1b, _, hmin⟩ := nextDiv_spec h1
              refine le_antisymm
                (hmin 3 (Nat.mem_divisors.mpr ⟨h3_cur, hm_cur.pos.ne'⟩) (by omega)) ?_
              rcases hm_cur.of_dvd_nat (Nat.dvd_of_mem_divisors hb_div) with ⟨t, ht⟩
              omega
            have hgd := (gapDual_spec hm_cur.pos h1).1
            unfold gapDual at hgd
            rwa [hnext1] at hgd
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simpa using h3a_5 a (by omega)
  · have ha2 : 2 ≤ a := by omega
    have h3a_ge9 : 9 ≤ 3 ^ a :=
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha2
    have hrewrite : 3 ^ a * 5 ^ b = (3 ^ a * 5) * 5 ^ (b - 1) := by
      conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one, ← mul_assoc]
    have hstep : ∀ c : ℕ, finsetBlocks 2 (3 ^ a * 5 ^ (c + 1)).divisors = 3 := by
      intro c
      induction c with
      | zero => simpa using h3a_5 a (by omega)
      | succ c ihc =>
        set M' := 3 ^ a * 5 ^ (c + 1)
        have hM'_odd : Odd M' := (Odd.pow odd_three).mul (Odd.pow ⟨2, by ring⟩)
        have h3M' : 3 ∣ M' :=
          dvd_mul_of_dvd_left
            ⟨3 ^ (a - 1), by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']⟩ _
        have h5c_pos : 1 ≤ 5 ^ (c + 1) := Nat.one_le_pow _ 5 (by omega)
        have h9M' : 9 ≤ M' := le_trans h3a_ge9 (le_mul_of_one_le_right (by omega) h5c_pos)
        clear ihc
        have hcur_eq : 3 ^ a * 5 ^ (c + 1 + 1) = M' * 5 := by simp only [M', pow_succ]; ring
        have hcur_odd : Odd (3 ^ a * 5 ^ (c + 1 + 1)) :=
          (Odd.pow odd_three).mul (Odd.pow ⟨2, by ring⟩)
        have h3cur : 3 ∣ 3 ^ a * 5 ^ (c + 1 + 1) := by
          rw [hcur_eq]; exact dvd_mul_of_dvd_left h3M' 5
        rw [odd_blocks_eq_three_iff hcur_odd h3cur (by rw [hcur_eq]; omega)]
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
          rcases Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hx_div) with ⟨u, w, hu, hw, rfl⟩
          obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow h3p).mp hu
          obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow h5p).mp hw
          by_cases hzero : i = 0 ∧ j = 0
          · simp [hzero.1, hzero.2]
          · by_cases htop : i = a - 1 ∧ j = c + 1 + 1
            · have hdiv3 : 3 ^ a * 5 ^ (c + 1 + 1) / 3 = 3 ^ (a - 1) * 5 ^ (c + 1 + 1) := by
                conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ', mul_assoc,
                  Nat.mul_div_cancel_left _ (by omega)]
              simp [htop.1, htop.2, hdiv3]
            · exfalso
              by_cases hjlt : j < c + 1 + 1
              · by_cases hi_pos : 1 ≤ i
                · have hz : 3 ^ (i - 1) * 5 ^ (j + 1) ∈ (3 ^ a * 5 ^ (c + 1 + 1)).divisors :=
                    Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega))
                      (Nat.pow_dvd_pow 5 (by omega)), hcur_odd.pos.ne'⟩
                  have hp1 : 3 ^ i = 3 * 3 ^ (i - 1) := by
                    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
                  have hp2 : 5 ^ (j + 1) = 5 * 5 ^ j := pow_succ' 5 j
                  have hpos : 0 < 3 ^ (i - 1) * 5 ^ j := by positivity
                  have hlt_z : 3 ^ i * 5 ^ j < 3 ^ (i - 1) * 5 ^ (j + 1) := by
                    rw [hp1, hp2]; linarith
                  have hgt_z := hall (3 ^ (i - 1) * 5 ^ (j + 1)) hz hlt_z
                  rw [hp1, hp2] at hgt_z; linarith
                · have hi0 : i = 0 := by omega
                  have hj1 : 1 ≤ j := by omega
                  have hz : 3 ^ 2 * 5 ^ (j - 1) ∈ (3 ^ a * 5 ^ (c + 1 + 1)).divisors :=
                    Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 ha2)
                      (Nat.pow_dvd_pow 5 (by omega)), hcur_odd.pos.ne'⟩
                  have hp2 : 5 ^ j = 5 * 5 ^ (j - 1) := by
                    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
                  have hpos : 0 < 5 ^ (j - 1) := by positivity
                  rw [hi0, pow_zero, one_mul] at hall
                  have := hall (3 ^ 2 * 5 ^ (j - 1)) hz (by nlinarith)
                  nlinarith
              · have hjeq : j = c + 1 + 1 := by omega
                have hilt : i + 2 ≤ a := by
                  by_cases hia : i = a
                  · rw [hia, hjeq] at hxy
                    have := Nat.le_of_dvd hcur_odd.pos (Nat.dvd_of_mem_divisors hy_div)
                    omega
                  · omega
                have hz : 3 ^ (i + 2) * 5 ^ (j - 1) ∈ (3 ^ a * 5 ^ (c + 1 + 1)).divisors :=
                  Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 hilt)
                    (Nat.pow_dvd_pow 5 (by omega)), hcur_odd.pos.ne'⟩
                have hp1 : 3 ^ (i + 2) = 9 * 3 ^ i := by rw [pow_add]; ring
                have hp2 : 5 ^ j = 5 * 5 ^ (j - 1) := by
                  conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
                have hpos : 0 < 3 ^ i * 5 ^ (j - 1) := by positivity
                have hlt_z : 3 ^ i * 5 ^ j < 3 ^ (i + 2) * 5 ^ (j - 1) := by
                  rw [hp1, hp2]; linarith
                have hgt_z := hall (3 ^ (i + 2) * 5 ^ (j - 1)) hz hlt_z
                rw [hp1, hp2] at hgt_z; linarith
        · intro x hx
          have h1 : 1 ∈ gapSet 2 (3 ^ a * 5 ^ (c + 1 + 1)).divisors := by
            refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hcur_odd.pos.ne',
              ⟨3, Nat.mem_divisors.mpr ⟨h3cur, hcur_odd.pos.ne'⟩, by omega⟩, fun z hz h1z => ?_⟩
            rcases hcur_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩
            omega
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · rw [Finset.mem_singleton.mp hx']
            have hnext1 : nextDiv (3 ^ a * 5 ^ (c + 1 + 1)) 1 = 3 := by
              obtain ⟨hb_div, _, _, hmin⟩ := nextDiv_spec h1
              refine le_antisymm
                (hmin 3 (Nat.mem_divisors.mpr ⟨h3cur, hcur_odd.pos.ne'⟩) (by omega)) ?_
              rcases hcur_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hb_div) with ⟨t, ht⟩
              omega
            have hgd := (gapDual_spec hcur_odd.pos h1).1
            unfold gapDual at hgd
            rwa [hnext1] at hgd
    clear hrewrite
    simpa [show b - 1 + 1 = b by omega] using hstep (b - 1)

private lemma oddPrime_two : oddPrime 2 = 7 := by
  have hp2 := oddPrime_prime 2
  have hgt5 : 5 < oddPrime 2 := oddPrime_one ▸ oddPrime_strictMono (by omega : 1 < 2)
  have hle7 : oddPrime 2 ≤ 7 := by
    apply oddPrime_le_of_notMem (by norm_num : Nat.Prime 7) ⟨3, by ring⟩
    intro i hi
    interval_cases i
    · rw [oddPrime_zero]; norm_num
    · rw [oddPrime_one]; norm_num
  have hne6 : oddPrime 2 ≠ 6 := fun h => by have := h ▸ hp2; norm_num at this
  omega

private lemma oddPrime_three : oddPrime 3 = 11 := by
  have hp3 := oddPrime_prime 3
  have hgt7 : 7 < oddPrime 3 := oddPrime_two ▸ oddPrime_strictMono (by omega : 2 < 3)
  have hle11 : oddPrime 3 ≤ 11 := by
    apply oddPrime_le_of_notMem (by norm_num : Nat.Prime 11) ⟨5, by ring⟩
    intro i hi
    interval_cases i
    · rw [oddPrime_zero]; norm_num
    · rw [oddPrime_one]; norm_num
    · rw [oddPrime_two]; norm_num
  have hodd := oddPrime_odd 3
  have hne9 : oddPrime 3 ≠ 9 := fun h => by have := h ▸ hp3; norm_num at this
  rcases hodd with ⟨t, ht⟩
  omega

private lemma blocks_1155 : finsetBlocks 2 (1155 : ℕ).divisors = 3 := by
  have hm : Odd (1155 : ℕ) := ⟨577, by ring⟩
  rw [odd_blocks_eq_three_iff hm (by norm_num) (by norm_num)]
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
    have hdvd : x ∣ 1155 := Nat.dvd_of_mem_divisors hx_div
    have hlt : x < 1155 :=
      lt_of_lt_of_le hxy (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hy_div))
    have hmem : ∀ z : ℕ, z ∣ 1155 → z ∈ (1155 : ℕ).divisors :=
      fun z hz => Nat.mem_divisors.mpr ⟨hz, by omega⟩
    have hno : ∀ z : ℕ, z ∣ 1155 → x < z → z ≤ 2 * x → False :=
      fun z hz h1 h2 => by have := hall z (hmem z hz) h1; omega
    have hfac : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by norm_num
    rw [hfac] at hdvd
    rcases Nat.dvd_mul.mp hdvd with ⟨d₃, r₃, hd₃, hr₃, rfl⟩
    rcases Nat.dvd_mul.mp hr₃ with ⟨d₅, r₅, hd₅, hr₅, rfl⟩
    rcases Nat.dvd_mul.mp hr₅ with ⟨d₇, d₁₁, hd₇, hd₁₁, rfl⟩
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd₃ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd₅ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd₇ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hd₁₁ with rfl | rfl
    · simp
    · exfalso; exact hno 15 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 11 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 105 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 7 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 77 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 55 (by norm_num) (by norm_num) (by norm_num)
    · simp
    · exfalso; exact hno 5 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 35 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 33 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 385 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 21 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 231 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; exact hno 165 (by norm_num) (by norm_num) (by norm_num)
    · exfalso; norm_num at hlt
  · intro x hx
    have h1 : (1 : ℕ) ∈ gapSet 2 (1155 : ℕ).divisors := by
      refine Finset.mem_filter.mpr ⟨by norm_num, ⟨3, by norm_num, by omega⟩, fun z hz h1z => ?_⟩
      rcases hm.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩
      omega
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1
    · rw [Finset.mem_singleton.mp hx']
      have hnext1 : nextDiv 1155 1 = 3 := by
        obtain ⟨hb_div, _, _, hmin⟩ := nextDiv_spec h1
        refine le_antisymm (hmin 3 (by norm_num) (by omega)) ?_
        rcases hm.of_dvd_nat (Nat.dvd_of_mem_divisors hb_div) with ⟨t, ht⟩
        omega
      have hgd := (gapDual_spec hm.pos h1).1
      unfold gapDual at hgd
      rwa [hnext1] at hgd

/-- Every nonincreasing odd-primorial-power `oddPrimorialPow r a` with `r ≥ 2` and positive
exponents has `finsetBlocks 2 = 3`, except `(r = 3, a = (1, 1, 1))`, namely `105 = 3 * 5 * 7`. -/
private lemma blocks_oddPrimorialPow_eq_three {r : ℕ} (hr : 2 ≤ r) {a : ℕ → ℕ}
    (ha_pos : ∀ i < r, 1 ≤ a i) (ha_mono : ∀ i j, i ≤ j → j < r → a j ≤ a i)
    (hne105 : ¬ (r = 3 ∧ a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1)) :
    finsetBlocks 2 (oddPrimorialPow r a).divisors = 3 := by
  have hcop_step : ∀ t : ℕ, Nat.Coprime (oddPrimorialPow t a) (oddPrime t) := fun t =>
    Nat.Coprime.prod_left (fun i hi =>
      ((Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime t)).mpr
        (oddPrime_strictMono (Finset.mem_range.mp hi)).ne).pow_left _)
  have h3_dvd : ∀ t : ℕ, 1 ≤ t → 3 ∣ oddPrimorialPow t a := by
    intro t ht
    unfold oddPrimorialPow
    have h0 : 0 ∈ Finset.range t := Finset.mem_range.mpr ht
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun i => oddPrime i ^ a i) h0)
    rw [oddPrime_zero]
    exact ⟨3 ^ (a 0 - 1), by
      have h0p := ha_pos 0 (by omega)
      conv_lhs => rw [show a 0 = (a 0 - 1) + 1 by omega, pow_succ']⟩
  have h5_ge : ∀ i : ℕ, 1 ≤ i → 5 ≤ oddPrime i := fun i hi => by
    rw [← oddPrime_one]
    exact (eq_or_lt_of_le hi).elim (fun h => by rw [h]) (fun h => (oddPrime_strictMono h).le)
  by_cases ha0_ge2 : 2 ≤ a 0
  · have hbase2 : finsetBlocks 2 (oddPrimorialPow 2 a).divisors = 3 ∧
        9 * oddPrime 2 ≤ 2 * oddPrimorialPow 2 a := by
      have heq2 : oddPrimorialPow 2 a = 3 ^ a 0 * 5 ^ a 1 := by
        simp [oddPrimorialPow, Finset.prod_range_succ, oddPrime_zero, oddPrime_one]
      rw [heq2, oddPrime_two]
      refine ⟨blocks_three_pow_mul_five_pow (ha_pos 1 (by omega))
        (ha_mono 0 1 (by omega) (by omega)),
        ?_⟩
      have h3ge : 9 ≤ 3 ^ a 0 :=
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ a 0 := Nat.pow_le_pow_right (by omega) ha0_ge2
      have h5ge : 5 ≤ 5 ^ a 1 := le_self_pow₀ (by norm_num) (by have := ha_pos 1 (by omega); omega)
      nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
    suffices h : finsetBlocks 2 (oddPrimorialPow (d + 2) a).divisors = 3 ∧
        9 * oddPrime (d + 2) ≤ 2 * oddPrimorialPow (d + 2) a from h.1
    clear hne105 hr
    have hrun : ∀ k : ℕ, k ≤ d →
        finsetBlocks 2 (oddPrimorialPow (k + 2) a).divisors = 3 ∧
        9 * oddPrime (k + 2) ≤ 2 * oddPrimorialPow (k + 2) a := by
      intro k hk
      induction k with
      | zero => exact hbase2
      | succ k ihk =>
        obtain ⟨ih_blk, ih_bnd⟩ := ihk (by omega)
        have hprod_step : oddPrimorialPow (k + 1 + 2) a =
            oddPrimorialPow (k + 2) a * oddPrime (k + 2) ^ a (k + 2) := by
          unfold oddPrimorialPow
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.prod_range_succ]
        rw [hprod_step]
        have hq5 : 5 ≤ oddPrime (k + 2) := h5_ge (k + 2) (by omega)
        have h9m : 9 ≤ oddPrimorialPow (k + 2) a := by omega
        refine ⟨odd_blocks_three_mul_prime_pow (oddPrimorialPow_odd _ a) (h3_dvd _ (by omega)) h9m
          (oddPrime_prime _) hq5 (hcop_step _) ih_blk ih_bnd, ?_⟩
        have hbert : oddPrime (k + 1 + 2) < 2 * oddPrime (k + 2) := by
          simpa [show k + 1 + 2 = (k + 2) + 1 by omega] using oddPrime_succ_lt_two_mul (k + 2)
        have hq_pow : 5 ≤ oddPrime (k + 2) ^ a (k + 2) := le_trans hq5
          (le_self_pow₀ (oddPrime_prime _).one_lt.le (by have := ha_pos (k + 2) (by omega); omega))
        nlinarith
    exact hrun d le_rfl
  · have ha_all1 : ∀ i < r, a i = 1 := by
      intro i hi
      have h1 := ha_pos i hi
      have h2 := ha_mono 0 i (Nat.zero_le i) hi
      omega
    rcases eq_or_lt_of_le hr with rfl | hr3
    · have heq : oddPrimorialPow 2 a = 3 ^ 1 * 5 ^ 1 := by
        simp [oddPrimorialPow, Finset.prod_range_succ, oddPrime_zero, oddPrime_one,
          ha_all1 0 (by omega), ha_all1 1 (by omega)]
      rw [heq]
      exact blocks_three_pow_mul_five_pow le_rfl le_rfl
    · have hr4 : 4 ≤ r := by
        by_contra hlt4
        have hreq : r = 3 := by omega
        exact hne105 ⟨hreq, ha_all1 0 (by omega), ha_all1 1 (by omega), ha_all1 2 (by omega)⟩
      have hbase4 : finsetBlocks 2 (oddPrimorialPow 4 a).divisors = 3 ∧
          9 * oddPrime 4 ≤ 2 * oddPrimorialPow 4 a := by
        have heq4 : oddPrimorialPow 4 a = 1155 := by
          simp [oddPrimorialPow, Finset.prod_range_succ, oddPrime_zero, oddPrime_one,
            oddPrime_two, oddPrime_three, ha_all1 0 (by omega), ha_all1 1 (by omega),
            ha_all1 2 (by omega), ha_all1 3 (by omega)]
        have hp4_lt : oddPrime 4 < 22 := by
          have := oddPrime_succ_lt_two_mul 3
          rwa [oddPrime_three] at this
        rw [heq4]
        exact ⟨blocks_1155, by omega⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr4
      suffices h : finsetBlocks 2 (oddPrimorialPow (d + 4) a).divisors = 3 ∧
          9 * oddPrime (d + 4) ≤ 2 * oddPrimorialPow (d + 4) a from h.1
      have hrun : ∀ k : ℕ, k ≤ d →
          finsetBlocks 2 (oddPrimorialPow (k + 4) a).divisors = 3 ∧
          9 * oddPrime (k + 4) ≤ 2 * oddPrimorialPow (k + 4) a := by
        intro k hk
        induction k with
        | zero => exact hbase4
        | succ k ihk =>
          obtain ⟨ih_blk, ih_bnd⟩ := ihk (by omega)
          have hprod_step : oddPrimorialPow (k + 1 + 4) a =
              oddPrimorialPow (k + 4) a * oddPrime (k + 4) ^ a (k + 4) := by
            unfold oddPrimorialPow
            rw [show k + 1 + 4 = (k + 4) + 1 by omega, Finset.prod_range_succ]
          rw [hprod_step]
          have hq5 : 5 ≤ oddPrime (k + 4) := h5_ge (k + 4) (by omega)
          refine ⟨odd_blocks_three_mul_prime_pow (oddPrimorialPow_odd _ a) (h3_dvd _ (by omega))
            (by omega) (oddPrime_prime _) hq5 (hcop_step _) ih_blk ih_bnd, ?_⟩
          have hbert : oddPrime (k + 1 + 4) < 2 * oddPrime (k + 4) := by
            simpa [show k + 1 + 4 = (k + 4) + 1 by omega] using oddPrime_succ_lt_two_mul (k + 4)
          have hq_pow : 5 ≤ oddPrime (k + 4) ^ a (k + 4) := by
            rw [ha_all1 (k + 4) (by omega), pow_one]; exact hq5
          nlinarith
      exact hrun d le_rfl

/-- Exact evaluation of the unique column-3 exception at row `n = 8`: `minOddWithDivisors 8 = 105`,
`twoDenseBlocks 105 = 4`, and `T 8 3 = 135` (`= 3^3 * 5`, odd). -/
theorem row8_col3_eq :
    T 8 3 = 135 ∧ minOddWithDivisors 8 = 105 ∧ twoDenseBlocks 105 = 4 := by
  have h105_odd : Odd (105 : ℕ) := ⟨52, by ring⟩
  have h105_card : (105 : ℕ).divisors.card = 8 := by
    have h105 : (105 : ℕ) = 3 * 5 * 7 := by norm_num
    have hc1 : Nat.Coprime (3 * 5) 7 := by norm_num
    have hc2 : Nat.Coprime 3 5 := by norm_num
    rw [h105, hc1.card_divisors_mul, hc2.card_divisors_mul,
      Nat.Prime.divisors (by norm_num : Nat.Prime 3),
      Nat.Prime.divisors (by norm_num : Nat.Prime 5),
      Nat.Prime.divisors (by norm_num : Nat.Prime 7)]
    norm_num
  have h105_blk : twoDenseBlocks 105 = 4 := by
    rw [twoDenseBlocks_eq_finsetBlocks,
      finsetBlocks_eq_one_add_card_gapSet 2 ⟨1, by norm_num⟩]
    have hgs : gapSet 2 (105 : ℕ).divisors = {1, 7, 35} := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨hx_div, ⟨y, hy_div, hxy⟩, hall⟩ := Finset.mem_filter.mp hx
        have hdvd : x ∣ 105 := Nat.dvd_of_mem_divisors hx_div
        have hlt : x < 105 :=
          lt_of_lt_of_le hxy (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hy_div))
        have hfac : (105 : ℕ) = 3 * (5 * 7) := by norm_num
        rw [hfac] at hdvd
        rcases Nat.dvd_mul.mp hdvd with ⟨d₃, r₃, hd₃, hr₃, rfl⟩
        rcases Nat.dvd_mul.mp hr₃ with ⟨d₅, d₇, hd₅, hd₇, rfl⟩
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd₃ with rfl | rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd₅ with rfl | rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd₇ with rfl | rfl
        · simp
        · simp
        · exfalso; have := hall 7 (by norm_num) (by norm_num); omega
        · simp
        · exfalso; have := hall 5 (by norm_num) (by norm_num); omega
        · exfalso; have := hall 35 (by norm_num) (by norm_num); omega
        · exfalso; have := hall 21 (by norm_num) (by norm_num); omega
        · exfalso; norm_num at hlt
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨by norm_num, ⟨3, by norm_num, by omega⟩,
            fun z hz h1z => ?_⟩
          rcases h105_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hz) with ⟨t, rfl⟩; omega
        · refine Finset.mem_filter.mpr ⟨by norm_num, ⟨15, by norm_num, by omega⟩,
            fun z hz h7z => ?_⟩
          have hdvd := Nat.dvd_of_mem_divisors hz
          by_contra hle
          interval_cases z <;> norm_num at hdvd
        · refine Finset.mem_filter.mpr ⟨by norm_num, ⟨105, by norm_num, by omega⟩,
            fun z hz h35z => ?_⟩
          obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hz
          have hkpos : 1 ≤ k := by by_contra h0; simp [show k = 0 by omega] at hk
          have hk1 : k = 1 := by
            have : k < 3 := by nlinarith
            have : k ≠ 2 := fun h2 => by rw [h2] at hk; omega
            omega
          rw [hk1, mul_one] at hk; omega
    rw [hgs]
    norm_num
  have hodd_lb : ∀ m : ℕ, Odd m → m.divisors.card = 8 → m = 105 ∨ 135 ≤ m := by
    intro m hm hc
    by_contra hlt
    have hm135 : m < 135 := by omega
    have hmne : m ≠ 105 := by omega
    set r := m.primeFactors.card
    have hprod : ∏ p ∈ m.primeFactors, (m.factorization p + 1) = 8 := by
      rw [← Nat.card_divisors hm.pos.ne']; exact hc
    have hge2 : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p + 1 := fun p hp => by
      have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.pos.ne'
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hr_le3 : r ≤ 3 := by
      have h2r : 2 ^ r ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
        simpa [r] using nat_prod_le_prod hge2
      rw [hprod] at h2r
      by_contra hgt
      have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpf3 : ∀ p ∈ m.primeFactors, 3 ≤ p := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have := hpp.two_le
      have : p ≠ 2 := fun h2 => (Nat.not_even_iff_odd.mpr hpo) (h2 ▸ even_two)
      omega
    have hfac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm.pos.ne'
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with hr0 | hr1 | hr2 | hr3
    · rw [Finset.card_eq_zero.mp hr0, Finset.prod_empty] at hprod; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hr1
      change (∏ x ∈ m.primeFactors, x ^ m.factorization x) = m at hfac
      rw [hp, Finset.prod_singleton] at hprod hfac
      have hp3 : 3 ≤ p := hpf3 p (by simp [hp])
      have : 3 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp3 7
      rw [show m.factorization p = 7 by omega] at hfac
      omega
    · obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.mp hr2
      wlog hlt_pq : p < q generalizing p q
      · exact this q p hpq.symm (by rw [Finset.pair_comm]; exact hp) (by omega)
      change (∏ x ∈ m.primeFactors, x ^ m.factorization x) = m at hfac
      rw [hp, Finset.prod_pair hpq] at hprod hfac
      have hp3 : 3 ≤ p := hpf3 p (by simp [hp])
      have hq5 : 5 ≤ q := by
        have hq3 := hpf3 q (by simp [hp])
        have hqo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simp [hp] : q ∈ m.primeFactors))
        rcases hqo with ⟨t, rfl⟩
        rcases hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simp [hp] : p ∈ m.primeFactors))
          with ⟨s, rfl⟩
        omega
      have h2a := hge2 p (by simp [hp])
      have h2b := hge2 q (by simp [hp])
      have hexp : m.factorization p = 3 ∧ m.factorization q = 1 ∨
          m.factorization p = 1 ∧ m.factorization q = 3 := by
        set fp := m.factorization p
        set fq := m.factorization q
        have hfp4 : fp ≤ 3 := by nlinarith
        have hfp1 : 1 ≤ fp := by omega
        interval_cases fp <;> omega
      rcases hexp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, pow_one] at hfac
        have : 3 ^ 3 * 5 ≤ p ^ 3 * q := Nat.mul_le_mul (Nat.pow_le_pow_left hp3 3) hq5
        omega
      · rw [ha, hb, pow_one] at hfac
        have : 3 * 5 ^ 3 ≤ p * q ^ 3 := Nat.mul_le_mul hp3 (Nat.pow_le_pow_left hq5 3)
        omega
    · obtain ⟨p, q, s, hpq, hps, hqs, hp⟩ := Finset.card_eq_three.mp hr3
      have h1_all : m.factorization p = 1 ∧ m.factorization q = 1 ∧ m.factorization s = 1 := by
        rw [hp, Finset.prod_insert (by simp [hpq, hps]), Finset.prod_pair hqs] at hprod
        set fp := m.factorization p
        set fq := m.factorization q
        set fs := m.factorization s
        have h2p : 2 ≤ fp + 1 := hge2 p (by simp [hp])
        have h2q : 2 ≤ fq + 1 := hge2 q (by simp [hp])
        have h2s : 2 ≤ fs + 1 := hge2 s (by simp [hp])
        have hqs4 : 4 ≤ (fq + 1) * (fs + 1) := Nat.mul_le_mul h2q h2s
        have hfp2 : fp + 1 = 2 := by nlinarith
        have hfq2 : fq + 1 = 2 := by nlinarith
        have hfs2 : fs + 1 = 2 := by nlinarith
        omega
      change (∏ x ∈ m.primeFactors, x ^ m.factorization x) = m at hfac
      have hfac_pqs : p * (q * s) = m := by
        rw [hp, Finset.prod_insert (by simp [hpq, hps]), Finset.prod_pair hqs,
          h1_all.1, h1_all.2.1, h1_all.2.2, pow_one, pow_one, pow_one] at hfac
        exact hfac
      have h3sub : m.primeFactors ≠ {3, 5, 7} := by
        intro heq
        apply hmne
        have hprod3 : (∏ x ∈ m.primeFactors, x) = m := by
          rw [hp, Finset.prod_insert (by simp [hpq, hps]), Finset.prod_pair hqs]; exact hfac_pqs
        rw [← hprod3, heq]; norm_num
      have hge11 : ∃ u ∈ m.primeFactors, 11 ≤ u := by
        by_contra hno
        apply h3sub
        have hsub : m.primeFactors ⊆ {3, 5, 7} := by
          intro u hu
          have hu3 := hpf3 u hu
          have hup := Nat.prime_of_mem_primeFactors hu
          have hult : u < 11 := Nat.lt_of_not_le (fun h => hno ⟨u, hu, h⟩)
          have hcases : u = 3 ∨ u = 5 ∨ u = 7 := by
            interval_cases u <;> simp_all [show ¬ Nat.Prime 4 by norm_num,
              show ¬ Nat.Prime 6 by norm_num, show ¬ Nat.Prime 8 by norm_num,
              show ¬ Nat.Prime 9 by norm_num, show ¬ Nat.Prime 10 by norm_num]
          rcases hcases with rfl | rfl | rfl <;> simp
        exact Finset.eq_of_subset_of_card_le hsub (by change 3 ≤ m.primeFactors.card; omega)
      obtain ⟨u, hu, hu11⟩ := hge11
      have hrest : (m.primeFactors.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hrest
      have hx_mem : x ∈ m.primeFactors :=
        Finset.mem_of_mem_erase (hxy_eq ▸ Finset.mem_insert_self x {y})
      have hy_mem : y ∈ m.primeFactors :=
        Finset.mem_of_mem_erase (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hx3 := hpf3 x hx_mem
      have hy3 := hpf3 y hy_mem
      have hx_odd := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hx_mem)
      have hy_odd := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hy_mem)
      have hxy15 : 15 ≤ x * y := by
        rcases lt_or_gt_of_ne hxy with hlt' | hgt'
        · have hy5 : 5 ≤ y := by rcases hx_odd with ⟨a, rfl⟩; rcases hy_odd with ⟨b, rfl⟩; omega
          nlinarith
        · have hx5 : 5 ≤ x := by rcases hx_odd with ⟨a, rfl⟩; rcases hy_odd with ⟨b, rfl⟩; omega
          nlinarith
      have hprod_m : m = u * (x * y) := by
        have hfac' : (∏ z ∈ m.primeFactors, z) = m := by
          rw [hp, Finset.prod_insert (by simp [hpq, hps]), Finset.prod_pair hqs]; exact hfac_pqs
        rw [← hfac', ← Finset.mul_prod_erase _ _ hu, hxy_eq, Finset.prod_pair hxy]
      nlinarith
  have hmin8 : minOddWithDivisors 8 = 105 := by
    apply le_antisymm (minOddWithDivisors_le h105_odd h105_card)
    obtain ⟨hm, hc⟩ := minOddWithDivisors_mem (by omega : 1 ≤ 8)
    rcases hodd_lb _ hm hc with heq | hge <;> omega
  have h135_mem : (135 : ℕ) ∈ TSet 8 3 := by
    have h135_eq : (135 : ℕ) = 3 ^ 3 * 5 ^ 1 := by norm_num
    have h135_odd : Odd (135 : ℕ) := ⟨67, by ring⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [oddDivisorCount_odd h135_odd, h135_eq,
        (by norm_num : Nat.Coprime (3 ^ 3) (5 ^ 1)).card_divisors_mul,
        Nat.divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.divisors_prime_pow (by norm_num : Nat.Prime 5)]
      simp
    · rw [twoDenseBlocks_eq_finsetBlocks, h135_eq]
      exact blocks_three_pow_mul_five_pow le_rfl (by omega)
  have hT83 : T 8 3 = 135 := by
    refine (T_eq_iff h135_mem).mpr ?_
    rintro w ⟨hw, hwn, hwk⟩
    obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
    rw [oddDivisorCount_two_pow_mul e hm] at hwn
    rcases hodd_lb m hm hwn with rfl | hge
    · cases e with
      | zero => simp [h105_blk] at hwk
      | succ e' =>
        have : 2 ≤ 2 ^ (e' + 1) := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ e' + 1)
        nlinarith
    · have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
      nlinarith
  exact ⟨hT83, hmin8, h105_blk⟩

/-- Complete characterization, universal oddness (Conjecture (1) at `k = 3`), and exact closed form
of column `k = 3` of OEIS A400412 for every `n ≥ 1`. -/
theorem col3_classification_and_odd (n : ℕ) (hn : 1 ≤ n) :
    (0 < T n 3 ↔ n = 3 ∨ (4 ≤ n ∧ ¬ n.Prime)) ∧
    (0 < T n 3 → Odd (T n 3)) ∧
    (0 < T n 3 → n ≠ 8 → T n 3 = minOddWithDivisors n) := by
  by_cases hn_small : n = 1 ∨ n = 2
  · rcases hn_small with rfl | rfl
    · have hz : T 1 3 = 0 := vanishing_and_prime_rows.1 1 3 (by omega)
      simp [hz]
    · have hz : T 2 3 = 0 := vanishing_and_prime_rows.1 2 3 (by omega)
      simp [hz]
  · by_cases hn3 : n = 3
    · subst hn3
      have hT33 : T 3 3 = 9 := by
        simpa using (vanishing_and_prime_rows.2.2 3 (by norm_num)).2.1
      have hmin3 : minOddWithDivisors 3 = 9 := by
        apply le_antisymm
        · refine minOddWithDivisors_le ⟨4, by ring⟩ ?_
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.divisors_prime_pow (by norm_num : Nat.Prime 3)]
          simp
        · obtain ⟨hm, hc⟩ := minOddWithDivisors_mem (by omega : 1 ≤ 3)
          obtain ⟨q, _, hq3, hmeq⟩ := odd_divisors_card_eq_prime hm (by norm_num) hc
          rw [hmeq]
          exact Nat.pow_le_pow_left hq3 2
      have h9odd : Odd (9 : ℕ) := ⟨4, by ring⟩
      simp [hT33, hmin3, h9odd]
    · have hn4 : 4 ≤ n := by omega
      by_cases hnp : n.Prime
      · have hz : T n 3 = 0 := (vanishing_and_prime_rows.2.2 n hnp).2.2 3 (by omega) (by omega)
        simp [hz, hnp, show n ≠ 3 by omega]
      · by_cases hn8 : n = 8
        · subst hn8
          have h8 := row8_col3_eq.1
          have h135 : Odd (135 : ℕ) := ⟨67, by ring⟩
          simp [h8, h135, show ¬ Nat.Prime 8 by norm_num]
        · obtain ⟨r, a, ha_pos, ha_mono, hmeq⟩ := minOddWithDivisors_eq_oddPrimorialPow hn
          obtain ⟨hm_odd, hm_card⟩ := minOddWithDivisors_mem hn
          have hr2 : 2 ≤ r := by
            by_contra hr_lt
            interval_cases r
            · simp only [oddPrimorialPow, Finset.range_zero, Finset.prod_empty] at hmeq
              rw [hmeq] at hm_card; simp at hm_card; omega
            · simp only [oddPrimorialPow, Finset.prod_range_one, oddPrime_zero] at hmeq
              have ha0 : a 0 = n - 1 := by
                rw [hmeq, Nat.divisors_prime_pow (by norm_num : Nat.Prime 3),
                  Finset.card_map, Finset.card_range] at hm_card
                omega
              obtain ⟨d, hd_dvd, hd1, hdn⟩ : ∃ d, d ∣ n ∧ 1 < d ∧ d < n := by
                have hd := Nat.minFac_dvd n
                have hdp := Nat.minFac_prime (by omega : n ≠ 1)
                exact ⟨n.minFac, hd, hdp.one_lt,
                  lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun h => hnp (h ▸ hdp))⟩
              obtain ⟨u, hu⟩ := hd_dvd
              have hu2 : 2 ≤ u := by nlinarith
              set cand := 3 ^ (u - 1) * 5 ^ (d - 1)
              have hcand_odd : Odd cand := (Odd.pow odd_three).mul (Odd.pow ⟨2, by ring⟩)
              have hcand_card : cand.divisors.card = n := by
                have hcop : Nat.Coprime (3 ^ (u - 1)) (5 ^ (d - 1)) :=
                  ((by norm_num : Nat.Coprime 3 5).pow _ _)
                rw [hcop.card_divisors_mul,
                  Nat.divisors_prime_pow (by norm_num : Nat.Prime 3),
                  Nat.divisors_prime_pow (by norm_num : Nat.Prime 5),
                  Finset.card_map, Finset.card_map, Finset.card_range, Finset.card_range,
                  show u - 1 + 1 = u by omega, show d - 1 + 1 = d by omega, mul_comm, ← hu]
              have hle := minOddWithDivisors_le hcand_odd hcand_card
              have hlt : cand < 3 ^ (n - 1) := by
                have h5lt : 5 ^ (d - 1) < (3 ^ u) ^ (d - 1) := by
                  refine Nat.pow_lt_pow_left ?_ (by omega)
                  calc 5 < 9 := by norm_num
                    _ = 3 ^ 2 := by norm_num
                    _ ≤ 3 ^ u := Nat.pow_le_pow_right (by omega) hu2
                calc
                  3 ^ (u - 1) * 5 ^ (d - 1) < 3 ^ (u - 1) * (3 ^ u) ^ (d - 1) :=
                    Nat.mul_lt_mul_of_pos_left h5lt (by positivity)
                  _ = 3 ^ (u - 1 + u * (d - 1)) := by rw [← pow_mul, ← pow_add]
                  _ = 3 ^ (n - 1) := by
                    congr 1
                    have hdu : d * u = u + u * (d - 1) := by
                      conv_lhs => rw [show d = 1 + (d - 1) by omega]
                      ring
                    omega
              rw [hmeq, ha0] at hle
              omega
          have hne105 : ¬ (r = 3 ∧ a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1) := by
            rintro ⟨rfl, h0, h1, h2⟩
            apply hn8
            rw [← hm_card, hmeq, oddPrimorialPow_divisors_card]
            simp [Finset.prod_range_succ, h0, h1, h2]
          have hblk : twoDenseBlocks (minOddWithDivisors n) = 3 := by
            rw [twoDenseBlocks_eq_finsetBlocks, hmeq]
            exact blocks_oddPrimorialPow_eq_three hr2 ha_pos ha_mono hne105
          have hmem : minOddWithDivisors n ∈ TSet n 3 :=
            ⟨hm_odd.pos, (oddDivisorCount_odd hm_odd).trans hm_card, hblk⟩
          have hTeq : T n 3 = minOddWithDivisors n := by
            refine (T_eq_iff hmem).mpr ?_
            rintro w ⟨hw, hwn, _⟩
            obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hw
            rw [oddDivisorCount_two_pow_mul e hm] at hwn
            calc
              minOddWithDivisors n = 1 * minOddWithDivisors n := (one_mul _).symm
              _ ≤ 2 ^ e * m := Nat.mul_le_mul (Nat.one_le_pow e 2 (by omega))
                  (minOddWithDivisors_le hm hwn)
          refine ⟨?_, fun _ => hTeq ▸ hm_odd, fun _ _ => hTeq⟩
          simp [hTeq, hm_odd.pos, hn4, hnp]

/-! ### Universal Column Non-Monotonicity -/

/-- Multiplying an odd integer `m` (`finsetBlocks 4 m.divisors = 1`) by `k - 1` large separated odd
primes produces an even integer `2 * m * q_1 * ... * q_{k-1}` with `2^(k-1) * τ(m)` odd divisors
(or with `(k-1)`-st power of one large prime: `2 * m * q^(k-1)`, having `k * τ(m)` odd divisors!)
and exactly `k` maximal `2`-dense divisor blocks! -/
private lemma blocks_two_mul_separated_prime_pow {m q d : ℕ} (hm : Odd m)
    (hm1 : finsetBlocks 4 m.divisors = 1) (hq : q.Prime) (hq_gt : 4 * m < q) :
    oddDivisorCount (2 * (m * q ^ d)) = (d + 1) * m.divisors.card ∧
    twoDenseBlocks (2 * (m * q ^ d)) = d + 1 := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by have := hm.pos; omega)
  have hcop : Nat.Coprime m q :=
    (hq.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd hm.pos hdvd; omega)).symm
  have hprod_odd : Odd (m * q ^ d) := hm.mul (Odd.pow hq_odd)
  have hv : 2 * (m * q ^ d) = 2 ^ 1 * (m * q ^ d) := by ring
  refine ⟨?_, ?_⟩
  · rw [hv, oddDivisorCount_two_pow_mul 1 hprod_odd, (hcop.pow_right d).card_divisors_mul,
      Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range, mul_comm]
  · rw [hv, twoDenseBlocks_two_pow_mul 1 hprod_odd]
    change finsetBlocks 4 (m * q ^ d).divisors = d + 1
    have hne : (m * q ^ d).divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hprod_odd.pos.ne'⟩
    rw [finsetBlocks_eq_one_add_card_gapSet 4 hne]
    rw [finsetBlocks_eq_one_add_card_gapSet 4 ⟨1, Nat.one_mem_divisors.mpr hm.pos.ne'⟩] at hm1
    have hemp_m : gapSet 4 m.divisors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hgs : gapSet 4 (m * q ^ d).divisors = (Finset.range d).image (fun j => m * q ^ j) := by
      ext x
      simp only [gapSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx, ⟨y, hy, hxy⟩, hall⟩
        rcases Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hx) with ⟨u, w, hu, hw, rfl⟩
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hw
        have hueq : u = m := by
          by_contra hne_u
          have hult : u < m := lt_of_le_of_ne (Nat.le_of_dvd hm.pos hu) hne_u
          have hng : u ∉ gapSet 4 m.divisors := by simp [hemp_m]
          rw [gapSet, Finset.mem_filter] at hng
          have : ∃ u' ∈ m.divisors, u < u' ∧ u' ≤ 4 * u := by
            by_contra hno
            apply hng
            exact ⟨Nat.mem_divisors.mpr ⟨hu, hm.pos.ne'⟩,
              ⟨m, Nat.mem_divisors.mpr ⟨dvd_rfl, hm.pos.ne'⟩, hult⟩,
              fun u' hu' huu => Nat.lt_of_not_le (fun hle => hno ⟨u', hu', huu, hle⟩)⟩
          rcases this with ⟨u', hu', huu', hu'4⟩
          have hz : u' * q ^ j ∈ (m * q ^ d).divisors := Nat.mem_divisors.mpr
            ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hu') (Nat.pow_dvd_pow q hj),
              hprod_odd.pos.ne'⟩
          have hgt := hall (u' * q ^ j) hz (Nat.mul_lt_mul_of_pos_right huu' (Nat.pow_pos hq.pos))
          have hle4 : u' * q ^ j ≤ 4 * (u * q ^ j) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu'4
          omega
        subst hueq
        have hjlt : j < d := by
          by_contra hge
          have hjeq : j = d := by omega
          rw [hjeq] at hxy
          have := Nat.le_of_dvd hprod_odd.pos (Nat.dvd_of_mem_divisors hy)
          omega
        exact ⟨j, hjlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have h1_in : m * q ^ j ∈ (m * q ^ d).divisors := Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow q (by omega)), hprod_odd.pos.ne'⟩
        have h2_in : q ^ (j + 1) ∈ (m * q ^ d).divisors := Nat.mem_divisors.mpr
          ⟨dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (by omega)) m, hprod_odd.pos.ne'⟩
        have hlt : m * q ^ j < q ^ (j + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hq.pos)
        refine ⟨h1_in, ⟨q ^ (j + 1), h2_in, hlt⟩, fun z hz hxz => ?_⟩
        rcases Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hz) with ⟨u, w, hu, hw, rfl⟩
        obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hw
        have hij : j + 1 ≤ i := by
          by_contra hle
          have hule : u ≤ m := Nat.le_of_dvd hm.pos hu
          have hqle : q ^ i ≤ q ^ j := Nat.pow_le_pow_right hq.pos (by omega)
          have := Nat.mul_le_mul hule hqle
          omega
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu hm.pos
        calc
          4 * (m * q ^ j) = 4 * m * q ^ j := (mul_assoc _ _ _).symm
          _ < q * q ^ j := Nat.mul_lt_mul_of_pos_right hq_gt (Nat.pow_pos hq.pos)
          _ = q ^ (j + 1) := (pow_succ' q j).symm
          _ ≤ q ^ i := Nat.pow_le_pow_right hq.pos hij
          _ ≤ u * q ^ i := le_mul_of_one_le_left (Nat.zero_le _) hu1
    rw [hgs, Finset.card_image_of_injective _ (fun i j h =>
      Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left hm.pos h)), Finset.card_range]
    omega

/-- Lower bound on `T (k * p) k` for any prime `p > k`: every `v` with `oddDivisorCount v = k * p`
has an odd prime factor of multiplicity `≥ p - 1`, hence `v ≥ 3 ^ (p - 1)`. -/
private lemma three_pow_le_of_prime_dvd_oddDivisorCount {v p : ℕ} (hv : 0 < v) (hp : p.Prime)
    (hdvd : p ∣ oddDivisorCount v) : 3 ^ (p - 1) ≤ v := by
  obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hv
  rw [oddDivisorCount_two_pow_mul e hm, Nat.card_divisors hm.pos.ne'] at hdvd
  change p ∣ ∏ q ∈ m.primeFactors, (m.factorization q + 1) at hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
  have hqp := Nat.prime_of_mem_primeFactors hq_mem
  have hqo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq3 : 3 ≤ q := by
    have := hqp.two_le
    have : q ≠ 2 := fun h2 => (Nat.not_even_iff_odd.mpr hqo) (h2 ▸ even_two)
    omega
  have hfq : p - 1 ≤ m.factorization q := by
    have := Nat.le_of_dvd (by omega) hq_dvd
    omega
  have hpow_dvd : q ^ (p - 1) ∣ m :=
    dvd_trans (Nat.pow_dvd_pow q hfq) (Nat.ordProj_dvd m q)
  calc
    3 ^ (p - 1) ≤ q ^ (p - 1) := Nat.pow_le_pow_left hq3 _
    _ ≤ m := Nat.le_of_dvd hm.pos hpow_dvd
    _ ≤ 2 ^ e * m := le_mul_of_one_le_left hm.pos.le (Nat.one_le_pow e 2 (by omega))

/-- Unconditional resolution of Hoft's column non-monotonicity observation (OEIS A400412): for
every column `k ≥ 1`, the sequence of positive values `T(n, k)` contains both infinitely many strict
inversions (`N ≤ n₁ < n₂` with `0 < T n₂ k < T n₁ k`) and infinitely many strict ascents
(`N ≤ m₁ < m₂` with `0 < T m₁ k < T m₂ k`). -/
theorem column_infinitely_nonmonotone (k N : ℕ) (hk : 1 ≤ k) :
    (∃ n₁ n₂ : ℕ, N ≤ n₁ ∧ n₁ < n₂ ∧ 0 < T n₂ k ∧ T n₂ k < T n₁ k) ∧
    (∃ m₁ m₂ : ℕ, N ≤ m₁ ∧ m₁ < m₂ ∧ 0 < T m₁ k ∧ T m₁ k < T m₂ k) := by
  let prim (r : ℕ) : ℕ := oddPrimorialPow r (fun _ => 1)
  have hprim_odd : ∀ r, Odd (prim r) := fun r => oddPrimorialPow_odd r _
  have hprim_card : ∀ r, (prim r).divisors.card = 2 ^ r := fun r => by
    simp [prim, oddPrimorialPow_divisors_card]
  have hprim_blk : ∀ r, finsetBlocks 4 (prim r).divisors = 1 := by
    intro r
    induction r with
    | zero => simp [prim, oddPrimorialPow, finsetBlocks, countBlocks]
    | succ r ih =>
      simp only [prim, oddPrimorialPow, Finset.prod_range_succ, pow_one]
      cases r with
      | zero =>
        simp only [Finset.prod_range_zero, one_mul, oddPrime_zero]
        have := finsetBlocks_prime_pow 4 (by norm_num : Nat.Prime 3) (a := 1)
        simpa using this
      | succ r' =>
        have hcop : Nat.Coprime (prim (r' + 1)) (oddPrime (r' + 1)) :=
          Nat.Coprime.prod_left (fun i hi => by
            simpa using (Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime (r' + 1))).mpr
              (oddPrime_strictMono (Finset.mem_range.mp hi)).ne)
        have hge : oddPrime r' ≤ prim (r' + 1) := by
          simp only [prim, oddPrimorialPow, Finset.prod_range_succ, pow_one]
          have : 1 ≤ ∏ i ∈ Finset.range r', oddPrime i :=
            Finset.prod_pos (fun i _ => (oddPrime_prime i).pos)
          nlinarith
        have hbert := oddPrime_succ_lt_two_mul r'
        have hfin := finsetBlocks_mul_pow_eq_one (M := 4) (a := 1) (by omega)
          (oddPrime_prime (r' + 1)) (hprim_odd (r' + 1)).pos hcop ih (by omega)
        simp only [prim, oddPrimorialPow, pow_one] at hfin
        exact hfin
  have hop_bound : ∀ i, oddPrime i ≤ 3 * 2 ^ i := by
    intro i
    induction i with
    | zero => simp [oddPrime_zero]
    | succ i ih =>
      have := oddPrime_succ_lt_two_mul i
      rw [pow_succ]
      omega
  have hprim_bound : ∀ r, prim r ≤ 2 ^ (r * r + r) := by
    intro r
    induction r with
    | zero => simp [prim, oddPrimorialPow]
    | succ r ih =>
      have hstep : prim (r + 1) = prim r * oddPrime r := by
        simp [prim, oddPrimorialPow, Finset.prod_range_succ]
      have hop : oddPrime r ≤ 2 ^ (r + 2) :=
        calc oddPrime r ≤ 3 * 2 ^ r := hop_bound r
          _ ≤ 4 * 2 ^ r := by omega
          _ = 2 ^ (r + 2) := by rw [pow_add]; ring
      rw [hstep]
      calc
        prim r * oddPrime r ≤ 2 ^ (r * r + r) * 2 ^ (r + 2) := Nat.mul_le_mul ih hop
        _ = 2 ^ (r * r + 2 * r + 2) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ ((r + 1) * (r + 1) + (r + 1)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hT_2r : ∀ r : ℕ, 1 ≤ r →
      0 < T (k * 2 ^ r) k ∧ T (k * 2 ^ r) k ≤ 2 * (8 ^ k * (prim r) ^ k) := by
    intro r _
    obtain ⟨q, hqp, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (4 * prim r) (by have := (hprim_odd r).pos; omega)
    obtain ⟨hc, hb⟩ := blocks_two_mul_separated_prime_pow (d := k - 1) (hprim_odd r) (hprim_blk r)
      hqp hq_gt
    rw [show k - 1 + 1 = k by omega] at hc hb
    rw [hprim_card r] at hc
    have hmem : 2 * (prim r * q ^ (k - 1)) ∈ TSet (k * 2 ^ r) k :=
      ⟨Nat.mul_pos (by omega) (Nat.mul_pos (hprim_odd r).pos (Nat.pow_pos hqp.pos)), hc, hb⟩
    refine ⟨T_pos_iff.mpr ⟨_, hmem⟩, le_trans (T_le_of_mem hmem) ?_⟩
    refine Nat.mul_le_mul_left 2 ?_
    have hq_bnd : q ^ (k - 1) ≤ (8 * prim r) ^ (k - 1) :=
      Nat.pow_le_pow_left (by omega) (k - 1)
    calc
      prim r * q ^ (k - 1) ≤ prim r * (8 * prim r) ^ (k - 1) :=
        Nat.mul_le_mul_left _ hq_bnd
      _ = 8 ^ (k - 1) * (prim r) ^ k := by
        rw [mul_pow, ← mul_left_comm, ← pow_succ', show k - 1 + 1 = k by omega]
      _ ≤ 8 ^ k * (prim r) ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hT_kp : ∀ p : ℕ, p.Prime → 3 ^ (p - 1) ≤ T (k * p) k ∧ 0 < T (k * p) k := by
    intro p hp
    have h3_odd : Odd (3 ^ (p - 1)) := Odd.pow odd_three
    have h3_blk : finsetBlocks 4 (3 ^ (p - 1)).divisors = 1 := by
      rw [finsetBlocks_prime_pow 4 (by norm_num : Nat.Prime 3)]; norm_num
    obtain ⟨q, hqp, hq_gt, _⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (4 * 3 ^ (p - 1)) (by positivity)
    obtain ⟨hc, hb⟩ := blocks_two_mul_separated_prime_pow (d := k - 1) h3_odd h3_blk hqp hq_gt
    rw [show k - 1 + 1 = k by omega] at hc hb
    have hp2 : 2 ≤ p := hp.two_le
    rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 3), Finset.card_map, Finset.card_range,
      show p - 1 + 1 = p by omega] at hc
    have hmem : 2 * (3 ^ (p - 1) * q ^ (k - 1)) ∈ TSet (k * p) k :=
      ⟨Nat.mul_pos (by omega) (Nat.mul_pos (by positivity) (Nat.pow_pos hqp.pos)), hc, hb⟩
    have hpos : 0 < T (k * p) k := T_pos_iff.mpr ⟨_, hmem⟩
    have hTmem := T_mem_of_nonempty ⟨_, hmem⟩
    refine ⟨three_pow_le_of_prime_dvd_oddDivisorCount hTmem.1 hp ⟨k, by rw [hTmem.2.1, mul_comm]⟩,
      hpos⟩
  have hexp_dom : ∃ r : ℕ, N + 10 ≤ r ∧ k * (r * r + r + 3) + 2 ≤ 2 ^ (r - 1) := by
    set R := N + k + 20
    refine ⟨R, by omega, ?_⟩
    have h2_quad : ∀ t : ℕ, 13 ≤ t → (t + 2) ^ 3 ≤ 2 ^ (t - 1) := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
      clear ht
      induction d with
      | zero => simp only [zero_add]; norm_num
      | succ d ih =>
        have hstep : (d + 1 + 13 + 2) ^ 3 ≤ 2 * (d + 13 + 2) ^ 3 := by
          set u := d + 15
          have hu : 15 ≤ u := by omega
          have h1 : (u + 1) ^ 3 = u ^ 3 + 3 * u ^ 2 + 3 * u + 1 := by ring
          have h2 : 3 * u ^ 2 + 3 * u + 1 ≤ u ^ 3 := by
            have : 4 * u ^ 2 ≤ u ^ 3 := by
              rw [show u ^ 3 = u * u ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
            nlinarith
          change (u + 1) ^ 3 ≤ 2 * u ^ 3
          omega
        calc
          (d + 1 + 13 + 2) ^ 3 ≤ 2 * (d + 13 + 2) ^ 3 := hstep
          _ ≤ 2 * 2 ^ (d + 13 - 1) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (d + 1 + 13 - 1) := by
            rw [← pow_succ']
            congr 1
    have hcube := h2_quad R (by omega)
    have hkR : k ≤ R := by omega
    have hpoly : k * (R * R + R + 3) + 2 ≤ (R + 2) ^ 3 := by nlinarith
    exact le_trans hpoly hcube
  constructor
  · obtain ⟨r, hrN, hrexp⟩ := hexp_dom
    obtain ⟨p, hqp, hp_gt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ (r - 1)) (by positivity)
    have hp_lt : p < 2 ^ r := by
      have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hne : p ≠ 2 ^ r := by
        intro heq
        have h2d : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (show r ≠ 0 by omega)
        have h2p : p = 2 := ((hqp.eq_one_or_self_of_dvd 2 h2d).resolve_left (by omega)).symm
        have : 2 ^ 9 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    refine ⟨k * p, k * 2 ^ r, ?_, Nat.mul_lt_mul_of_pos_left hp_lt hk, (hT_2r r (by omega)).1, ?_⟩
    · have : r ≤ 2 ^ (r - 1) := by nlinarith
      nlinarith
    · calc
        T (k * 2 ^ r) k ≤ 2 * (8 ^ k * (prim r) ^ k) := (hT_2r r (by omega)).2
        _ ≤ 2 * ((2 ^ 3) ^ k * (2 ^ (r * r + r)) ^ k) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hprim_bound r) k))
        _ = 2 ^ (k * (r * r + r + 3) + 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
          congr 1
          ring
        _ < 2 ^ (2 ^ (r - 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
        _ ≤ 3 ^ (p - 1) :=
          le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ T (k * p) k := (hT_kp p hqp).1
  · obtain ⟨r, hrN, _⟩ := hexp_dom
    have hpos1 := (hT_2r r (by omega)).1
    set B := T (k * 2 ^ r) k + k * 2 ^ r + N + 3
    obtain ⟨p, hqp, hp_gt, _⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
    have h2r_lt_p : 2 ^ r < p :=
      lt_of_le_of_lt (le_mul_of_one_le_left (Nat.zero_le _) hk) (by omega)
    refine ⟨k * 2 ^ r, k * p, ?_, Nat.mul_lt_mul_of_pos_left h2r_lt_p hk, hpos1, ?_⟩
    · have : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
      nlinarith
    · have h3_gt : B < 3 ^ (p - 1) :=
        calc B ≤ p - 1 := by omega
          _ < 2 ^ (p - 1) := Nat.lt_two_pow_self
          _ ≤ 3 ^ (p - 1) := Nat.pow_le_pow_left (by omega) _
      exact lt_of_lt_of_le (by omega) (hT_kp p hqp).1

/-! ## Section 5: Chebyshev `B_30` Short-Interval Primes, Conjecture (2), and Rows `2 * p` -/

/-- Chebyshev's multinomial quotient `(30 m)! m! / ((15 m)! (10 m)! (6 m)!)`, whose prime-power
exponents are governed by the `{0, 1}`-valued step function
`⌊30 t⌋ + ⌊t⌋ - ⌊15 t⌋ - ⌊10 t⌋ - ⌊6 t⌋`. -/
private def chebyshevB30 (m : ℕ) : ℕ :=
  (30 * m).factorial * m.factorial /
    ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial)

private def c30Nat : ℕ :=
  2 ^ 14 * 3 ^ 9 * 5 ^ 5

private lemma chebyshev_step_floor (a d : ℕ) (hd : 0 < d) :
    15 * a / d + (10 * a / d + 6 * a / d) ≤ 30 * a / d + a / d ∧
    30 * a / d + a / d ≤ 15 * a / d + (10 * a / d + 6 * a / d) + 1 := by
  set q := a / d
  set r := a % d
  have ha : a = d * q + r := (Nat.div_add_mod a d).symm
  have hr : r < d := Nat.mod_lt a hd
  have hdiv : ∀ c : ℕ, c * a / d = c * q + c * r / d := fun c => by
    rw [ha, show c * (d * q + r) = c * r + d * (c * q) by ring,
      Nat.add_mul_div_left _ _ hd, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  set k := 30 * r / d
  have hk_lt : k < 30 := Nat.div_lt_of_lt_mul (by linarith)
  have hk_lo : d * k ≤ 30 * r := Nat.mul_div_le (30 * r) d
  have hk_hi : 30 * r < (k + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hsub_div : ∀ b c : ℕ, b * c = 30 → c * r / d = k / b := fun b c hbc => by
    have hbpos : 0 < b := by by_contra h0; simp [show b = 0 by omega] at hbc
    have hqb : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
    have hrb : k % b < b := Nat.mod_lt k hbpos
    apply le_antisymm
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
      have h1 : b * (c * r) = 30 * r := by rw [← mul_assoc, hbc]
      have h2 : k + 1 ≤ b * (k / b + 1) := by linarith
      have h3 : (k + 1) * d ≤ b * ((k / b + 1) * d) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right d h2
      exact lt_of_mul_lt_mul_left (by linarith) (Nat.zero_le b)
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      have h1 : b * (c * r) = 30 * r := by rw [← mul_assoc, hbc]
      have h2 : b * (k / b) ≤ k := Nat.mul_div_le k b
      have h3 : b * (k / b * d) ≤ d * k := by
        rw [← mul_assoc, mul_comm d k]; exact Nat.mul_le_mul_right d h2
      exact le_of_mul_le_mul_left (by linarith) hbpos
  rw [hsub_div 2 15 (by norm_num), hsub_div 3 10 (by norm_num), hsub_div 5 6 (by norm_num)]
  change 15 * q + k / 2 + (10 * q + k / 3 + (6 * q + k / 5)) ≤ 30 * q + k + q ∧
    30 * q + k + q ≤ 15 * q + k / 2 + (10 * q + k / 3 + (6 * q + k / 5)) + 1
  have hk_ineq : k / 2 + k / 3 + k / 5 ≤ k ∧ k ≤ k / 2 + k / 3 + k / 5 + 1 := by
    interval_cases k <;> omega
  omega

private lemma chebyshevB30_dvd_and_pos (m : ℕ) :
    (15 * m).factorial * (10 * m).factorial * (6 * m).factorial ∣
      (30 * m).factorial * m.factorial ∧
    0 < chebyshevB30 m := by
  set num := (30 * m).factorial * m.factorial
  set den := (15 * m).factorial * (10 * m).factorial * (6 * m).factorial
  have hnum0 : num ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hden0 : den ≠ 0 := mul_ne_zero
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  have hdvd : den ∣ num := by
    rw [← Nat.factorization_le_iff_dvd hden0 hnum0]
    intro p
    by_cases hp : p.Prime
    · set L := Nat.log p (30 * m) + 1
      have hff : ∀ k : ℕ, k ≤ 30 * m →
          k.factorial.factorization p = ∑ i ∈ Finset.Ico 1 L, k / p ^ i :=
        fun k hk => Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right hk))
      have h150 := Nat.factorial_ne_zero (15 * m)
      have h100 := Nat.factorial_ne_zero (10 * m)
      have h60 := Nat.factorial_ne_zero (6 * m)
      dsimp only [num, den]
      rw [Nat.factorization_mul (mul_ne_zero h150 h100) h60, Nat.factorization_mul h150 h100,
        Nat.factorization_mul (Nat.factorial_ne_zero (30 * m)) (Nat.factorial_ne_zero m)]
      simp only [Finsupp.add_apply]
      rw [hff (15 * m) (by omega), hff (10 * m) (by omega), hff (6 * m) (by omega),
        hff (30 * m) le_rfl, hff m (by omega),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := (chebyshev_step_floor m (p ^ i) (Nat.pow_pos hp.pos)).1
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨hdvd, ?_⟩
  unfold chebyshevB30
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum0) hdvd) (Nat.pos_of_ne_zero hden0)

private lemma chebyshevB30_lcmUpto_dvd (m : ℕ) :
    chebyshevB30 m ∣ Nat.lcmUpto (30 * m) ∧
    Nat.lcmUpto (30 * m) ∣ chebyshevB30 m * Nat.lcmUpto (6 * m) := by
  obtain ⟨hdvd, hBpos⟩ := chebyshevB30_dvd_and_pos m
  have hB0 : chebyshevB30 m ≠ 0 := hBpos.ne'
  have hl30 : Nat.lcmUpto (30 * m) ≠ 0 := Nat.lcmUpto_ne_zero _
  have hl6 : Nat.lcmUpto (6 * m) ≠ 0 := Nat.lcmUpto_ne_zero _
  have hfac_B : ∀ {p : ℕ}, p.Prime →
      (chebyshevB30 m).factorization p =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1),
          ((30 * m / p ^ i + m / p ^ i) -
            (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i)) := by
    intro p hp
    have hmul : chebyshevB30 m *
        ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial) =
        (30 * m).factorial * m.factorial := Nat.div_mul_cancel hdvd
    have hden0 : (15 * m).factorial * (10 * m).factorial * (6 * m).factorial ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)
    have hf := congrArg (fun x => x.factorization p) hmul
    set L := Nat.log p (30 * m) + 1
    have hff : ∀ k : ℕ, k ≤ 30 * m →
        k.factorial.factorization p = ∑ i ∈ Finset.Ico 1 L, k / p ^ i :=
      fun k hk => Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right hk))
    have h150 := Nat.factorial_ne_zero (15 * m)
    have h100 := Nat.factorial_ne_zero (10 * m)
    have h60 := Nat.factorial_ne_zero (6 * m)
    rw [Nat.factorization_mul hB0 hden0, Nat.factorization_mul (mul_ne_zero h150 h100) h60,
      Nat.factorization_mul h150 h100,
      Nat.factorization_mul (Nat.factorial_ne_zero (30 * m)) (Nat.factorial_ne_zero m)] at hf
    simp only [Finsupp.add_apply] at hf
    rw [hff (15 * m) (by omega), hff (10 * m) (by omega), hff (6 * m) (by omega),
      hff (30 * m) le_rfl, hff m (by omega)] at hf
    have hsum_eq :
        (∑ i ∈ Finset.Ico 1 L,
          ((30 * m / p ^ i + m / p ^ i) -
            (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i))) +
        ((∑ i ∈ Finset.Ico 1 L, 15 * m / p ^ i) +
          (∑ i ∈ Finset.Ico 1 L, 10 * m / p ^ i) +
          (∑ i ∈ Finset.Ico 1 L, 6 * m / p ^ i)) =
        (∑ i ∈ Finset.Ico 1 L, 30 * m / p ^ i) + (∑ i ∈ Finset.Ico 1 L, m / p ^ i) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := (chebyshev_step_floor m (p ^ i) (Nat.pow_pos hp.pos)).1
      omega
    omega
  constructor
  · rw [← Nat.factorization_le_iff_dvd hB0 hl30]
    intro p
    by_cases hp : p.Prime
    · rw [hfac_B hp, Nat.factorization_lcmUpto (30 * m) hp]
      calc
        ∑ i ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1),
            ((30 * m / p ^ i + m / p ^ i) -
              (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i))
          ≤ ∑ _i ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1), 1 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have := (chebyshev_step_floor m (p ^ i) (Nat.pow_pos hp.pos)).2
            omega
        _ = Nat.log p (30 * m) := by simp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rw [← Nat.factorization_le_iff_dvd hl30 (mul_ne_zero hB0 hl6)]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hB0 hl6, Finsupp.add_apply, hfac_B hp,
        Nat.factorization_lcmUpto (30 * m) hp, Nat.factorization_lcmUpto (6 * m) hp]
      have hlog_le : Nat.log p (6 * m) ≤ Nat.log p (30 * m) :=
        Nat.log_mono_right (by omega)
      have hones : Nat.log p (30 * m) - Nat.log p (6 * m) ≤
          ∑ i ∈ Finset.Ico (Nat.log p (6 * m) + 1) (Nat.log p (30 * m) + 1),
            ((30 * m / p ^ i + m / p ^ i) -
              (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i)) := by
        calc
          Nat.log p (30 * m) - Nat.log p (6 * m)
            = ∑ _i ∈ Finset.Ico (Nat.log p (6 * m) + 1) (Nat.log p (30 * m) + 1), 1 := by
              simp
          _ ≤ _ := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            simp only [Finset.mem_Ico] at hi
            have hpi_gt : 6 * m < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
            have hm_pos : 0 < m := by
              by_contra hm0; simp [show m = 0 by omega] at hi; omega
            have hpi_le : p ^ i ≤ 30 * m :=
              Nat.pow_le_of_le_log (show 30 * m ≠ 0 by omega) (by omega)
            have h6z : 6 * m / p ^ i = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hpi_gt)
            have hmz : m / p ^ i = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
            have hpos_pi : 0 < p ^ i := Nat.pow_pos hp.pos
            set k := 30 * m / p ^ i
            have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hpos_pi).mpr (by linarith)
            have hk4 : k ≤ 4 :=
              Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos_pi).mpr (by linarith))
            have hk_hi : 30 * m < (k + 1) * p ^ i :=
              (Nat.div_lt_iff_lt_mul hpos_pi).mp (Nat.lt_succ_self k)
            have h15_le : 15 * m / p ^ i ≤ k / 2 := by
              have : k + 1 ≤ 2 * (k / 2 + 1) := by omega
              exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos_pi).mpr (by nlinarith))
            have h10_le : 10 * m / p ^ i ≤ k / 3 := by
              have : k + 1 ≤ 3 * (k / 3 + 1) := by omega
              exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos_pi).mpr (by nlinarith))
            rw [h6z, hmz]
            omega
      have hsub_sum :
          ∑ i ∈ Finset.Ico (Nat.log p (6 * m) + 1) (Nat.log p (30 * m) + 1),
            ((30 * m / p ^ i + m / p ^ i) -
              (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i)) ≤
          ∑ i ∈ Finset.Ico 1 (Nat.log p (30 * m) + 1),
            ((30 * m / p ^ i + m / p ^ i) -
              (15 * m / p ^ i + 10 * m / p ^ i + 6 * m / p ^ i)) :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Elementary two-sided growth bounds `c30Nat ^ m ≤ 30 * m * chebyshevB30 m` (for `m ≥ 1`) and
`chebyshevB30 m ≤ c30Nat ^ m` (for all `m`), proved directly by pairing the eight coprime residues
`{1, 7, 11, 13, 17, 19, 23, 29}` against `{6, 10, 12, 15, 18, 20, 24, 30}` without Stirling's
formula. -/
private lemma chebyshevB30_bounds :
    (∀ m : ℕ, chebyshevB30 m ≤ c30Nat ^ m) ∧
    (∀ m : ℕ, 1 ≤ m → c30Nat ^ m ≤ 30 * m * chebyshevB30 m) := by
  have hfact_step : ∀ k t : ℕ, (t + k).factorial =
      t.factorial * ∏ j ∈ Finset.range k, (t + j + 1) := by
    intro k t
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show t + (k + 1) = (t + k) + 1 by omega, Nat.factorial_succ, ih,
        Finset.prod_range_succ]
      ring
  let P8 (m : ℕ) : ℕ :=
    (30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
      (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)
  let Q8 (m : ℕ) : ℕ :=
    (30 * m + 6) * (30 * m + 10) * (30 * m + 12) * (30 * m + 15) *
      (30 * m + 18) * (30 * m + 20) * (30 * m + 24) * (30 * m + 30)
  have hrec : ∀ m : ℕ, chebyshevB30 (m + 1) * Q8 m = c30Nat * chebyshevB30 m * P8 m := by
    intro m
    obtain ⟨hd0, _⟩ := chebyshevB30_dvd_and_pos m
    obtain ⟨hd1, _⟩ := chebyshevB30_dvd_and_pos (m + 1)
    set D0 := (15 * m).factorial * (10 * m).factorial * (6 * m).factorial
    have hD0_pos : 0 < D0 := Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    set R15 := ∏ j ∈ Finset.range 15, (15 * m + j + 1)
    set R10 := ∏ j ∈ Finset.range 10, (10 * m + j + 1)
    set R6 := ∏ j ∈ Finset.range 6, (6 * m + j + 1)
    set R30 := ∏ j ∈ Finset.range 30, (30 * m + j + 1)
    have hRpos : 0 < D0 * (R15 * R10 * R6) := Nat.mul_pos hD0_pos (Nat.mul_pos
      (Nat.mul_pos (Finset.prod_pos (fun _ _ => by omega))
        (Finset.prod_pos (fun _ _ => by omega)))
      (Finset.prod_pos (fun _ _ => by omega)))
    have hD1 : (15 * (m + 1)).factorial * (10 * (m + 1)).factorial * (6 * (m + 1)).factorial =
        D0 * (R15 * R10 * R6) := by
      rw [show 15 * (m + 1) = 15 * m + 15 by ring, hfact_step 15 (15 * m),
        show 10 * (m + 1) = 10 * m + 10 by ring, hfact_step 10 (10 * m),
        show 6 * (m + 1) = 6 * m + 6 by ring, hfact_step 6 (6 * m)]
      ring
    have hN1 : (30 * (m + 1)).factorial * (m + 1).factorial =
        ((30 * m).factorial * m.factorial) * (R30 * (m + 1)) := by
      rw [show 30 * (m + 1) = 30 * m + 30 by ring, hfact_step 30 (30 * m),
        Nat.factorial_succ]
      ring
    have hpoly : R30 * (m + 1) * Q8 m = c30Nat * (R15 * R10 * R6) * P8 m := by
      simp only [R30, R15, R10, R6, P8, Q8, c30Nat, Finset.prod_range_succ,
        Finset.prod_range_zero, one_mul]
      ring
    apply Nat.eq_of_mul_eq_mul_right hRpos
    calc
      chebyshevB30 (m + 1) * Q8 m * (D0 * (R15 * R10 * R6))
          = (chebyshevB30 (m + 1) * (D0 * (R15 * R10 * R6))) * Q8 m := by ring
      _ = ((30 * m).factorial * m.factorial) * (R30 * (m + 1) * Q8 m) := by
          rw [← hD1]; dsimp only [chebyshevB30]; rw [Nat.div_mul_cancel hd1, hN1]; ring
      _ = (chebyshevB30 m * D0) * (c30Nat * (R15 * R10 * R6) * P8 m) := by
          have hB0 : chebyshevB30 m * D0 = (30 * m).factorial * m.factorial :=
            Nat.div_mul_cancel hd0
          rw [hB0, hpoly]
      _ = c30Nat * chebyshevB30 m * P8 m * (D0 * (R15 * R10 * R6)) := by ring
  have hQ8_pos : ∀ m : ℕ, 0 < Q8 m := fun m => by dsimp only [Q8]; positivity
  constructor
  · intro m
    induction m with
    | zero => simp [chebyshevB30]
    | succ m ih =>
      have hPQ : P8 m ≤ Q8 m := by
        dsimp only [P8, Q8]
        gcongr <;> omega
      apply le_of_mul_le_mul_right _ (hQ8_pos m)
      calc
        chebyshevB30 (m + 1) * Q8 m = c30Nat * chebyshevB30 m * P8 m := hrec m
        _ ≤ c30Nat * c30Nat ^ m * Q8 m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c30Nat ih) hPQ
        _ = c30Nat ^ (m + 1) * Q8 m := by rw [pow_succ']
  · intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction d with
    | zero =>
      have h1 : c30Nat ≤ 30 * chebyshevB30 1 := by
        have hspec := hrec 0
        have hb0 : chebyshevB30 0 = 1 := by simp [chebyshevB30]
        rw [hb0, mul_one] at hspec
        have h30P : Q8 0 ≤ 30 * P8 0 := by norm_num [P8, Q8]
        have hmul : c30Nat * Q8 0 ≤ 30 * chebyshevB30 1 * Q8 0 := by nlinarith
        exact le_of_mul_le_mul_right hmul (hQ8_pos 0)
      simpa [c30Nat] using h1
    | succ d ih =>
      have ih' := ih (by omega)
      set m := d + 1
      have hQP : (30 * m) * Q8 m ≤ (30 * (m + 1)) * P8 m := by
        have h7 :
            (30 * m + 6) * (30 * m + 10) * (30 * m + 12) * (30 * m + 15) *
              (30 * m + 18) * (30 * m + 20) * (30 * m + 24) ≤
            (30 * m + 7) * (30 * m + 11) * (30 * m + 13) * (30 * m + 17) *
              (30 * m + 19) * (30 * m + 23) * (30 * m + 29) := by
          gcongr <;> omega
        have h1 : 30 * m ≤ 30 * m + 1 := by omega
        have h2 : 30 * m + 30 = 30 * (m + 1) := by ring
        calc
          30 * m * Q8 m = (30 * (m + 1)) * (30 * m) *
              ((30 * m + 6) * (30 * m + 10) * (30 * m + 12) * (30 * m + 15) *
                (30 * m + 18) * (30 * m + 20) * (30 * m + 24)) := by
              dsimp only [Q8]; rw [h2]; ring
          _ ≤ (30 * (m + 1)) * (30 * m + 1) *
              ((30 * m + 7) * (30 * m + 11) * (30 * m + 13) * (30 * m + 17) *
                (30 * m + 19) * (30 * m + 23) * (30 * m + 29)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h7
          _ = 30 * (m + 1) * P8 m := by dsimp only [P8]; ring
      apply le_of_mul_le_mul_right _ (hQ8_pos m)
      calc
        c30Nat ^ (m + 1) * Q8 m = c30Nat * c30Nat ^ m * Q8 m := by rw [pow_succ']
        _ ≤ c30Nat * (30 * m * chebyshevB30 m) * Q8 m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c30Nat ih')
        _ = c30Nat * chebyshevB30 m * (30 * m * Q8 m) := by ring
        _ ≤ c30Nat * chebyshevB30 m * (30 * (m + 1) * P8 m) :=
          Nat.mul_le_mul_left _ hQP
        _ = 30 * (m + 1) * (chebyshevB30 (m + 1) * Q8 m) := by rw [hrec m]; ring
        _ = 30 * (m + 1) * chebyshevB30 (m + 1) * Q8 m := by ring

/-- Upper and lower Chebyshev `ψ` bounds with explicit constants `log c30Nat / 24` and
`log c30Nat / 30` (`4 / 30 - 3 / 24 = 1 / 120 > 0`). -/
private lemma chebyshev_psi_two_sided :
    (∀ n : ℕ, Chebyshev.psi n ≤
      (Real.log c30Nat / 24) * (n : ℝ) + 2 * Real.log c30Nat * Real.sqrt (n : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * Real.log c30Nat - Real.log (30 * m) ≤ Chebyshev.psi (30 * m)) := by
  have hc30_pos : (0 : ℝ) < c30Nat := by unfold c30Nat; positivity
  have hlog_pos : 0 < Real.log c30Nat := Real.log_pos (by unfold c30Nat; norm_num)
  constructor
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        rw [Nat.cast_zero, Chebyshev.psi_zero, Real.sqrt_zero]
        positivity
      · set m := (n + 29) / 30
        have hm1 : 1 ≤ m := by omega
        have hn_le : n ≤ 30 * m := by omega
        have hm_le : 30 * m ≤ n + 29 := by omega
        have hdvd := (chebyshevB30_lcmUpto_dvd m).2
        have hBm : (chebyshevB30 m : ℝ) ≤ (c30Nat : ℝ) ^ m := by
          exact_mod_cast chebyshevB30_bounds.1 m
        have hle_nat : (Nat.lcmUpto (30 * m) : ℝ) ≤
            (c30Nat : ℝ) ^ m * (Nat.lcmUpto (6 * m) : ℝ) := by
          have h1 : (Nat.lcmUpto (30 * m) : ℝ) ≤
              (chebyshevB30 m : ℝ) * (Nat.lcmUpto (6 * m) : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (chebyshevB30_dvd_and_pos m).2
              (Nat.lcmUpto_pos _)) hdvd
          exact le_trans h1 (mul_le_mul_of_nonneg_right hBm (Nat.cast_nonneg _))
        have hstep : Chebyshev.psi ((30 * m : ℕ) : ℝ) ≤
            (m : ℝ) * Real.log c30Nat + Chebyshev.psi ((6 * m : ℕ) : ℝ) := by
          rw [Chebyshev.psi_eq_log_lcmUpto (30 * m), Chebyshev.psi_eq_log_lcmUpto (6 * m)]
          calc
            Real.log (Nat.lcmUpto (30 * m))
                ≤ Real.log ((c30Nat : ℝ) ^ m * Nat.lcmUpto (6 * m)) :=
              Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos _) hle_nat
            _ = Real.log ((c30Nat : ℝ) ^ m) + Real.log (Nat.lcmUpto (6 * m)) :=
              Real.log_mul (pow_ne_zero m hc30_pos.ne')
                (by exact_mod_cast Nat.lcmUpto_ne_zero _)
            _ = (m : ℝ) * Real.log c30Nat + Real.log (Nat.lcmUpto (6 * m)) := by
              rw [Real.log_pow]
        by_cases hm_gt1 : 2 ≤ m
        · have hn31 : 31 ≤ n := by omega
          have hlt : 6 * m < n := by omega
          have hih := ih (6 * m) hlt
          have h6_cast : ((6 * m : ℕ) : ℝ) = 6 * (m : ℝ) := by push_cast; ring
          have hm_real : 30 * (m : ℝ) ≤ (n : ℝ) + 29 := by exact_mod_cast hm_le
          have hn_real : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn31
          have hsq_half : Real.sqrt ((6 * m : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
            have h12 : ((6 * m : ℕ) : ℝ) ≤ (9 / 16 : ℝ) * (n : ℝ) := by
              rw [h6_cast]; linarith
            have hrhs : (0 : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (n : ℝ) := by positivity
            rw [← Real.sqrt_sq hrhs]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            linarith
          have hsq5 : (5 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hsqrt_step : (29 / 24 : ℝ) + 2 * Real.sqrt ((6 * m : ℕ) : ℝ) ≤
              2 * Real.sqrt (n : ℝ) := by linarith
          have hlin : (m : ℝ) * Real.log c30Nat +
              ((Real.log c30Nat / 24) * ((6 * m : ℕ) : ℝ) +
                2 * Real.log c30Nat * Real.sqrt ((6 * m : ℕ) : ℝ)) ≤
              (Real.log c30Nat / 24) * (n : ℝ) +
                2 * Real.log c30Nat * Real.sqrt (n : ℝ) := by
            have h1 : (m : ℝ) * Real.log c30Nat +
                (Real.log c30Nat / 24) * ((6 * m : ℕ) : ℝ) ≤
                (Real.log c30Nat / 24) * (n : ℝ) + (29 / 24 : ℝ) * Real.log c30Nat := by
              rw [h6_cast]
              have hmul := mul_le_mul_of_nonneg_left hm_real
                (show (0 : ℝ) ≤ Real.log c30Nat / 24 by positivity)
              linarith
            have h2 := mul_le_mul_of_nonneg_left hsqrt_step hlog_pos.le
            linarith
          have hmono : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi ((30 * m : ℕ) : ℝ) :=
            Chebyshev.psi_mono (by exact_mod_cast hn_le)
          linarith
        · have hm_eq1 : m = 1 := by omega
          have hpsi6 : Chebyshev.psi (6 : ℕ) ≤ Real.log 64 := by
            rw [Chebyshev.psi_eq_log_lcmUpto 6]
            refine Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos 6) ?_
            have h60 : Nat.lcmUpto 6 ≤ 64 := by
              have hdvd60 : Nat.lcmUpto 6 ∣ 60 := by
                refine Finset.lcm_dvd (fun x hx => ?_)
                obtain ⟨hx1, hx6⟩ := Finset.mem_Icc.mp hx
                interval_cases x <;> norm_num
              exact le_trans (Nat.le_of_dvd (by omega) hdvd60) (by omega)
            exact_mod_cast h60
          have h64_lt : Real.log 64 ≤ (1 / 4 : ℝ) * Real.log c30Nat := by
            have h1 : (64 : ℝ) ^ 4 ≤ c30Nat := by unfold c30Nat; norm_num
            have h2 := Real.log_le_log (by positivity) h1
            rw [Real.log_pow, Nat.cast_ofNat] at h2
            linarith
          rw [hm_eq1] at hstep hn_le
          have hmono : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi ((30 * 1 : ℕ) : ℝ) :=
            Chebyshev.psi_mono (by exact_mod_cast hn_le)
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
          simp only [Nat.cast_one, one_mul, mul_one] at hstep hmono
          nlinarith
  · intro m hm
    have hdvd := (chebyshevB30_lcmUpto_dvd m).1
    have hlo : (c30Nat : ℝ) ^ m ≤ (30 * m : ℝ) * (chebyshevB30 m : ℝ) := by
      have := chebyshevB30_bounds.2 m hm
      exact_mod_cast this
    have hle : (chebyshevB30 m : ℝ) ≤ (Nat.lcmUpto (30 * m) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd
    have hmul : (c30Nat : ℝ) ^ m ≤ (30 * m : ℝ) * (Nat.lcmUpto (30 * m) : ℝ) :=
      le_trans hlo (mul_le_mul_of_nonneg_left hle (by positivity))
    have hlog := Real.log_le_log (pow_pos hc30_pos m) hmul
    rw [Real.log_pow, Real.log_mul (by positivity)
      (by exact_mod_cast Nat.lcmUpto_ne_zero _),
      ← Chebyshev.psi_eq_log_lcmUpto (30 * m)] at hlog
    push_cast at hlog
    linarith

/-- For every `j ≥ 1`, there exists an odd prime `q` with `3^(j + 1) < 2 * q` and `q < 2 * 3^j`
(so both `q ≤ 2 * 3^j` and `3^(j + 1) ≤ 2 * q`). Verified directly for `1 ≤ j ≤ 12` and derived
for all `j ≥ 13` from `chebyshev_psi_two_sided` and `Chebyshev.psi_sub_theta_le`. -/
private lemma exists_prime_in_three_pow_interval (j : ℕ) (hj : 1 ≤ j) :
    ∃ q : ℕ, q.Prime ∧ 3 ^ (j + 1) < 2 * q ∧ q < 2 * 3 ^ j := by
  by_cases hsmall : j ≤ 12
  · interval_cases j
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1097, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3299, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨9851, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨29527, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨88589, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨265729, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨797171, by norm_num, by norm_num, by norm_num⟩
  · have hj11 : 13 ≤ j := by omega
    set X := (3 ^ (j + 1) + 1) / 2
    set Y := 2 * 3 ^ j - 1
    have h3j_ge : 3 ^ 13 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj11
    have h3j1 : 3 ^ (j + 1) = 3 * 3 ^ j := pow_succ' 3 j
    set m := Y / 30
    have hm1 : 1 ≤ m := by omega
    have h30m_le : 30 * m ≤ Y := Nat.mul_div_le Y 30
    have h30m_gt : Y - 29 ≤ 30 * m := by omega
    have hexp1_lo : (2695 / 1000 : ℝ) < Real.exp 1 := by
      have h1 : (61 / 60 : ℝ) ≤ Real.exp (1 / 60) := by
        linarith [Real.add_one_le_exp (1 / 60 : ℝ)]
      calc (2695 / 1000 : ℝ) < (61 / 60 : ℝ) ^ 60 := by norm_num
        _ ≤ (Real.exp (1 / 60)) ^ 60 := pow_le_pow_left₀ (by norm_num) h1 60
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp1_hi : Real.exp 1 < (276 / 100 : ℝ) := by
      have h1 : (39 / 40 : ℝ) ≤ Real.exp (-1 / 40) := by
        linarith [Real.add_one_le_exp (-1 / 40 : ℝ)]
      have h2 : (39 / 40 : ℝ) ^ 40 ≤ Real.exp (-1) :=
        calc (39 / 40 : ℝ) ^ 40 ≤ (Real.exp (-1 / 40)) ^ 40 :=
              pow_le_pow_left₀ (by norm_num) h1 40
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 * (39 / 40 : ℝ) ^ 40 ≤ 1 :=
        calc Real.exp 1 * (39 / 40 : ℝ) ^ 40 ≤ Real.exp 1 * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have h4 : (1 : ℝ) < (276 / 100 : ℝ) * (39 / 40 : ℝ) ^ 40 := by norm_num
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h4) (by positivity)
    have hlog_lo : (27 : ℝ) < Real.log c30Nat := by
      rw [Real.lt_log_iff_exp_lt (by unfold c30Nat; positivity)]
      calc Real.exp 27 = (Real.exp 1) ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (276 / 100 : ℝ) ^ 27 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_hi.le 27
        _ < c30Nat := by unfold c30Nat; norm_num
    have hlog_hi : Real.log c30Nat < (28 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by unfold c30Nat; positivity)]
      calc (c30Nat : ℝ) < (2695 / 1000 : ℝ) ^ 28 := by unfold c30Nat; norm_num
        _ ≤ (Real.exp 1) ^ 28 := pow_le_pow_left₀ (by norm_num) hexp1_lo.le 28
        _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
    have hpsi_Y : (m : ℝ) * Real.log c30Nat - Real.log (30 * m) ≤ Chebyshev.psi (30 * m) :=
      chebyshev_psi_two_sided.2 m hm1
    have hpsi_X : Chebyshev.psi X ≤
        (Real.log c30Nat / 24) * (X : ℝ) + 2 * Real.log c30Nat * Real.sqrt (X : ℝ) :=
      chebyshev_psi_two_sided.1 X
    have htheta_X : Chebyshev.theta X ≤ Chebyshev.psi X := Chebyshev.theta_le_psi X
    have hdiff_Y : Chebyshev.psi (30 * m) - Chebyshev.theta (30 * m) ≤
        2 * Real.sqrt (30 * m) * Real.log (30 * m) := by
      simpa using Chebyshev.psi_sub_theta_le (x := ((30 * m : ℕ) : ℝ))
        (by exact_mod_cast (show 1 ≤ 30 * m by omega))
    have h30m_real_pos : (1 : ℝ) ≤ (30 * m : ℝ) := by
      exact_mod_cast (show 1 ≤ 30 * m by omega)
    have hsqrt_bnd : Real.sqrt (30 * m) * Real.log (30 * m) ≤
        (1 / 110 : ℝ) * (30 * m : ℝ) := by
      set u : ℝ := (30 * m : ℝ)
      have hu_ge : (3188616 : ℝ) ≤ u := by
        have hnat : (3188616 : ℕ) ≤ 30 * m := by
          have : 3 ^ 13 = 1594323 := by norm_num
          omega
        have hc : ((3188616 : ℕ) : ℝ) ≤ ((30 * m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hc
        linarith
      have hu_pos : 0 < u := by linarith
      set s := Real.sqrt u
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_sq : s * s = u := Real.mul_self_sqrt hu_pos.le
      have hs_ge : (1785 : ℝ) ≤ s := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1785)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hlog_s : Real.log s ≤ s / 220 := by
        have h1 := Real.log_le_sub_one_of_pos (x := s / 1785) (by positivity)
        have hlog1785 : Real.log 1785 < (8 : ℝ) := by
          have hsq : Real.log (1785 ^ 2 : ℝ) < (16 : ℝ) := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            calc (1785 ^ 2 : ℝ) < (2695 / 1000 : ℝ) ^ 16 := by norm_num
              _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) hexp1_lo.le 16
              _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
          rw [Real.log_pow, Nat.cast_ofNat] at hsq
          linarith
        have hsplit : Real.log (s / 1785) = Real.log s - Real.log 1785 :=
          Real.log_div hs_pos.ne' (by norm_num)
        linarith
      have hlog_u : Real.log u = 2 * Real.log s := by
        rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne']
        ring
      rw [hlog_u]
      have : s * (2 * Real.log s) ≤ s * (2 * (s / 220)) :=
        mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      nlinarith
    have hlog_30m : Real.log (30 * m) ≤ Real.sqrt (30 * m) * Real.log (30 * m) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (30 * m) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h30m_real_pos
      have h2 : 0 ≤ Real.log (30 * m) := Real.log_nonneg h30m_real_pos
      nlinarith
    have htheta_lt : Chebyshev.theta X < Chebyshev.theta Y := by
      have htheta_mono : Chebyshev.theta (30 * m) ≤ Chebyshev.theta Y :=
        Chebyshev.theta_mono (by exact_mod_cast h30m_le)
      set T3 : ℝ := (3 : ℝ) ^ j
      have hT3_ge : (1594323 : ℝ) ≤ T3 := by
        have hn : (1594323 : ℕ) ≤ 3 ^ j := by norm_num at h3j_ge; omega
        have hr : ((1594323 : ℕ) : ℝ) ≤ ((3 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hn
        push_cast at hr; linarith
      have hX_le : (X : ℝ) ≤ (3 / 2 : ℝ) * T3 + 1 := by
        have hn : 2 * X ≤ 3 * 3 ^ j + 1 := by omega
        have hr : ((2 * X : ℕ) : ℝ) ≤ ((3 * 3 ^ j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn
        push_cast at hr; linarith
      have h30m_lo : 2 * T3 - 30 ≤ (30 * m : ℝ) := by
        have hn : 2 * 3 ^ j ≤ 30 * m + 30 := by omega
        have hr : ((2 * 3 ^ j : ℕ) : ℝ) ≤ ((30 * m + 30 : ℕ) : ℝ) := Nat.cast_le.mpr hn
        push_cast at hr; linarith
      have h30m_hi : (30 * m : ℝ) ≤ 2 * T3 := by
        have hn : 30 * m ≤ 2 * 3 ^ j := by omega
        have hr : ((30 * m : ℕ) : ℝ) ≤ ((2 * 3 ^ j : ℕ) : ℝ) := Nat.cast_le.mpr hn
        push_cast at hr; linarith
      have hgap : (Real.log c30Nat / 24) * (X : ℝ) + 2 * Real.log c30Nat * Real.sqrt (X : ℝ) <
          (m : ℝ) * Real.log c30Nat - 3 * ((1 / 110 : ℝ) * (30 * m : ℝ)) := by
        have h1 : (Real.log c30Nat / 24) * (X : ℝ) ≤
            (Real.log c30Nat / 24) * ((3 / 2 : ℝ) * T3 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hsqX : Real.sqrt (X : ℝ) ≤ (1 / 1000 : ℝ) * T3 := by
          have hrhs : (0 : ℝ) ≤ (1 / 1000 : ℝ) * T3 := by linarith
          rw [← Real.sqrt_sq hrhs]
          refine Real.sqrt_le_sqrt ?_
          nlinarith
        have hsqX' : 2 * Real.log c30Nat * Real.sqrt (X : ℝ) ≤
            (1 / 500 : ℝ) * Real.log c30Nat * T3 := by
          have := mul_le_mul_of_nonneg_left hsqX (show (0 : ℝ) ≤ 2 * Real.log c30Nat by linarith)
          linarith
        have h2 : (Real.log c30Nat / 30) * (2 * T3 - 30) ≤ (m : ℝ) * Real.log c30Nat := by
          have hm_lo : (2 * T3 - 30) / 30 ≤ (m : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hm_lo (show 0 ≤ Real.log c30Nat by linarith)
          linarith
        have h3 : (117 / 2000 : ℝ) < (13 / 6000 : ℝ) * Real.log c30Nat := by linarith
        have h4 : (Real.log c30Nat / 30) * (2 * T3 - 30) -
            (Real.log c30Nat / 24) * ((3 / 2 : ℝ) * T3 + 1) -
            (1 / 500 : ℝ) * Real.log c30Nat * T3 =
            (13 / 6000 : ℝ) * Real.log c30Nat * T3 - (25 / 24 : ℝ) * Real.log c30Nat := by ring
        have h5 : (117 / 2000 : ℝ) * T3 ≤ (13 / 6000 : ℝ) * Real.log c30Nat * T3 :=
          mul_le_mul_of_nonneg_right h3.le (by linarith)
        linarith
      have hcast30 : Chebyshev.theta ((30 * m : ℕ) : ℝ) = Chebyshev.theta (30 * m) := by
        push_cast; rfl
      have hcast30p : Chebyshev.psi ((30 * m : ℕ) : ℝ) = Chebyshev.psi (30 * m) := by
        push_cast; rfl
      linarith
    by_contra hno
    have hle_YX : Chebyshev.theta Y ≤ Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_sum_primesLE_log Y, Chebyshev.theta_eq_sum_primesLE_log X]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => by
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpY : p ≤ Y := by have := Finset.mem_range.mp hp'.1; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp'.2⟩
      by_contra hgt
      exact hno ⟨p, hp'.2, by omega, by omega⟩
    linarith

/-! ### Exact Classification of `m` with `m.divisors.card = 2 * p` and Alternating Block Formula -/

private lemma odd_divisors_card_eq_two_mul_prime {m p : ℕ} (hm : Odd m) (hp : p.Prime)
    (hc : m.divisors.card = 2 * p) :
    (∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ m = q ^ (2 * p - 1)) ∨
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ 3 ≤ q₁ ∧ 3 ≤ q₂ ∧ q₁ ≠ q₂ ∧
      m = q₁ * q₂ ^ (p - 1)) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hprod : ∏ r ∈ m.primeFactors, (m.factorization r + 1) = 2 * p := by
    rw [← Nat.card_divisors hm0]; exact hc
  have hge2 : ∀ r ∈ m.primeFactors, 2 ≤ m.factorization r + 1 := fun r hr => by
    have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr) hm0
      (Nat.dvd_of_mem_primeFactors hr)
    omega
  have hpf3 : ∀ r ∈ m.primeFactors, 3 ≤ r := fun r hr => by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hro := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
    have := hrp.two_le
    have : r ≠ 2 := fun h2 => (Nat.not_even_iff_odd.mpr hro) (h2 ▸ even_two)
    omega
  have hfac : (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m :=
    Nat.prod_factorization_pow_eq_self hm0
  have hdvd_p : ∃ q₂ ∈ m.primeFactors, p ∣ m.factorization q₂ + 1 :=
    hp.prime.exists_mem_finset_dvd ⟨2, by rw [hprod, mul_comm]⟩
  obtain ⟨q₂, hq₂_mem, hq₂_dvd⟩ := hdvd_p
  rw [← Finset.mul_prod_erase _ _ hq₂_mem] at hprod
  obtain ⟨t, ht⟩ := hq₂_dvd
  have ht_pos : 1 ≤ t := by
    by_contra h0; simp [show t = 0 by omega] at ht
  have ht_dvd2 : t * ∏ r ∈ m.primeFactors.erase q₂, (m.factorization r + 1) = 2 :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [ht] at hprod; linarith)
  have ht_cases : t = 2 ∨ t = 1 := by
    have : t ∣ 2 := ⟨_, ht_dvd2.symm⟩
    have := Nat.le_of_dvd (by omega) this
    omega
  rcases ht_cases with rfl | rfl
  · left
    have hrest1 : ∏ r ∈ m.primeFactors.erase q₂, (m.factorization r + 1) = 1 := by omega
    have hpf_eq : m.primeFactors = {q₂} := by
      ext r
      simp only [Finset.mem_singleton]
      refine ⟨fun hr => ?_, fun hr => hr ▸ hq₂_mem⟩
      by_contra hne
      have hd1 : m.factorization r + 1 ∣ 1 :=
        hrest1 ▸ Finset.dvd_prod_of_mem (fun x => m.factorization x + 1)
          (Finset.mem_erase.mpr ⟨hne, hr⟩)
      have := hge2 r hr
      have := Nat.le_of_dvd (by omega) hd1
      omega
    refine ⟨q₂, Nat.prime_of_mem_primeFactors hq₂_mem, hpf3 q₂ hq₂_mem, ?_⟩
    change (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m at hfac
    rw [hpf_eq, Finset.prod_singleton, show m.factorization q₂ = 2 * p - 1 by omega] at hfac
    exact hfac.symm
  · right
    have hrest2 : ∏ r ∈ m.primeFactors.erase q₂, (m.factorization r + 1) = 2 := by linarith
    have hne_er : (m.primeFactors.erase q₂).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.prod_empty] at hrest2
      omega
    obtain ⟨q₁, hq₁_er⟩ := hne_er
    have hq₁_mem : q₁ ∈ m.primeFactors := Finset.mem_of_mem_erase hq₁_er
    have hq₁_ne : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₁_er).1
    rw [← Finset.mul_prod_erase _ _ hq₁_er] at hrest2
    have hfq₁_ge := hge2 q₁ hq₁_mem
    have hfq₁_eq : m.factorization q₁ + 1 = 2 := by
      have hd2 : m.factorization q₁ + 1 ∣ 2 := ⟨_, hrest2.symm⟩
      have := Nat.le_of_dvd (by omega) hd2
      omega
    have hrest1 : ∏ r ∈ (m.primeFactors.erase q₂).erase q₁, (m.factorization r + 1) = 1 := by
      rw [hfq₁_eq] at hrest2; omega
    have her_eq : m.primeFactors.erase q₂ = {q₁} := by
      ext r
      simp only [Finset.mem_singleton]
      refine ⟨fun hr => ?_, fun hr => hr ▸ hq₁_er⟩
      by_contra hne
      have hd1 : m.factorization r + 1 ∣ 1 :=
        hrest1 ▸ Finset.dvd_prod_of_mem (fun x => m.factorization x + 1)
          (Finset.mem_erase.mpr ⟨hne, hr⟩)
      have := hge2 r (Finset.mem_of_mem_erase hr)
      have := Nat.le_of_dvd (by omega) hd1
      omega
    refine ⟨q₁, q₂, Nat.prime_of_mem_primeFactors hq₁_mem,
      Nat.prime_of_mem_primeFactors hq₂_mem, hpf3 q₁ hq₁_mem, hpf3 q₂ hq₂_mem, hq₁_ne, ?_⟩
    change (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m at hfac
    rw [← Finset.mul_prod_erase _ _ hq₂_mem, her_eq, Finset.prod_singleton,
      show m.factorization q₂ = p - 1 by omega, show m.factorization q₁ = 1 by omega,
      pow_one, mul_comm] at hfac
    exact hfac.symm

/-- Complete closed-form evaluation of `finsetBlocks M (q₁ * q₂^a).divisors` for any `M ≥ 2`,
`a ≥ 1`, and distinct primes `q₁ ≠ q₂`:
- If `q₂ ≤ M`: `1` when `q₁ ≤ M * q₂^a`, and `2` when `M * q₂^a < q₁`.
- If `M < q₂` and `q₂^a < q₁`: `2 * a + 1` when `q₁ ≤ M * q₂^a`, and `2 * a + 2` when
  `M * q₂^a < q₁`.
- If `M < q₂` and `q₂^j < q₁ < q₂^(j + 1)` with `0 ≤ j < a`:
  - `2 * j + 1` if `q₁ ≤ M * q₂^j` and `q₂^(j + 1) ≤ M * q₁`;
  - `a + 1 + j` if `q₁ ≤ M * q₂^j` and `M * q₁ < q₂^(j + 1)`;
  - `a + 2 + j` if `M * q₂^j < q₁` and `q₂^(j + 1) ≤ M * q₁`;
  - `2 * a + 2` if `M * q₂^j < q₁` and `M * q₁ < q₂^(j + 1)`. -/
private lemma finsetBlocks_prime_mul_prime_pow (M : ℕ) (_hM : 2 ≤ M) {q₁ q₂ a : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (ha : 1 ≤ a) :
    (q₂ ≤ M →
      finsetBlocks M (q₁ * q₂ ^ a).divisors = if q₁ ≤ M * q₂ ^ a then 1 else 2) ∧
    (M < q₂ → q₂ ^ a < q₁ →
      finsetBlocks M (q₁ * q₂ ^ a).divisors =
        if q₁ ≤ M * q₂ ^ a then 2 * a + 1 else 2 * a + 2) ∧
    (∀ j < a, M < q₂ → q₂ ^ j < q₁ → q₁ < q₂ ^ (j + 1) →
      finsetBlocks M (q₁ * q₂ ^ a).divisors =
        if q₁ ≤ M * q₂ ^ j then
          if q₂ ^ (j + 1) ≤ M * q₁ then 2 * j + 1 else a + 1 + j
        else
          if q₂ ^ (j + 1) ≤ M * q₁ then a + 2 + j else 2 * a + 2) := by
  set m := q₁ * q₂ ^ a
  have hm_pos : 0 < m := Nat.mul_pos hq₁.pos (Nat.pow_pos hq₂.pos)
  have hm_ne : m.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
  have hmem_iff : ∀ x : ℕ, x ∈ m.divisors ↔
      (∃ i ≤ a, x = q₂ ^ i) ∨ (∃ i ≤ a, x = q₁ * q₂ ^ i) := by
    intro x
    rw [Nat.mem_divisors]
    simp only [hm_pos.ne', ne_eq, not_false_eq_true, and_true]
    constructor
    · intro hdvd
      rcases Nat.dvd_mul.mp hdvd with ⟨u, w, hu, hw, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq₂).mp hw
      rcases (Nat.dvd_prime hq₁).mp hu with rfl | rfl
      · exact Or.inl ⟨i, hi, one_mul _⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q₂ hi) q₁
      · exact Nat.mul_dvd_mul_left q₁ (Nat.pow_dvd_pow q₂ hi)
  have hdisj_sets : ∀ i₁ i₂ : ℕ, q₂ ^ i₁ ≠ q₁ * q₂ ^ i₂ := by
    intro i₁ i₂ heq
    have hdvd : q₁ ∣ q₂ ^ i₁ := ⟨q₂ ^ i₂, heq⟩
    have hq₁_dvd : q₁ ∣ q₂ := hq₁.prime.dvd_of_dvd_pow hdvd
    exact hne ((hq₂.eq_one_or_self_of_dvd q₁ hq₁_dvd).resolve_left hq₁.one_lt.ne')
  have hcard_split : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i ≤ a, q₂ ^ i ∈ gapSet M m.divisors ↔ P i) →
      (∀ i ≤ a, q₁ * q₂ ^ i ∈ gapSet M m.divisors ↔ Q i) →
      (gapSet M m.divisors).card =
        ((Finset.range (a + 1)).filter P).card + ((Finset.range (a + 1)).filter Q).card := by
    intro P Q _ _ hP hQ
    set A := ((Finset.range (a + 1)).filter P).image (fun i => q₂ ^ i)
    set B := ((Finset.range (a + 1)).filter Q).image (fun i => q₁ * q₂ ^ i)
    have hge : gapSet M m.divisors = A ∪ B := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        Nat.lt_succ_iff]
      constructor
      · intro hx
        have hxd := (Finset.mem_filter.mp hx).1
        rcases (hmem_iff x).mp hxd with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i, ⟨hi, (hP i hi).mp hx⟩, rfl⟩
        · exact Or.inr ⟨i, ⟨hi, (hQ i hi).mp hx⟩, rfl⟩
      · rintro (⟨i, ⟨hi, hpi⟩, rfl⟩ | ⟨i, ⟨hi, hqi⟩, rfl⟩)
        · exact (hP i hi).mpr hpi
        · exact (hQ i hi).mpr hqi
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨i₂, _, heq⟩
      exact hdisj_sets i₁ i₂ heq.symm
    rw [hge, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Nat.pow_right_injective hq₂.two_le),
      Finset.card_image_of_injective _ (fun i₁ i₂ h =>
        Nat.pow_right_injective hq₂.two_le (Nat.eq_of_mul_eq_mul_left hq₁.pos h))]
  have hgap_iff : ∀ d ≤ a, ∀ x : ℕ, (x = q₂ ^ d ∨ x = q₁ * q₂ ^ d) →
      (x ∈ gapSet M m.divisors ↔
        x < q₁ * q₂ ^ a ∧
        (∀ i ≤ a, x < q₂ ^ i → M * x < q₂ ^ i) ∧
        (∀ i ≤ a, x < q₁ * q₂ ^ i → M * x < q₁ * q₂ ^ i)) := by
    intro d hd x hx_form
    have hx_mem : x ∈ m.divisors := (hmem_iff x).mpr
      (hx_form.elim (fun h => Or.inl ⟨d, hd, h⟩) (fun h => Or.inr ⟨d, hd, h⟩))
    simp only [gapSet, Finset.mem_filter, hx_mem, true_and]
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hall⟩
      refine ⟨lt_of_lt_of_le hxy (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hy)),
        fun i hi hlt => hall _ ((hmem_iff _).mpr (Or.inl ⟨i, hi, rfl⟩)) hlt,
        fun i hi hlt => hall _ ((hmem_iff _).mpr (Or.inr ⟨i, hi, rfl⟩)) hlt⟩
    · rintro ⟨hlt_top, h1, h2⟩
      refine ⟨⟨q₁ * q₂ ^ a, (hmem_iff _).mpr (Or.inr ⟨a, le_rfl, rfl⟩), hlt_top⟩,
        fun y hy hxy => ?_⟩
      rcases (hmem_iff y).mp hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact h1 i hi hxy
      · exact h2 i hi hxy
  have h1_not_max : ∀ i ≤ a, q₂ ^ i < q₁ * q₂ ^ a := fun i hi =>
    calc q₂ ^ i ≤ q₂ ^ a := Nat.pow_le_pow_right hq₂.pos hi
      _ = 1 * q₂ ^ a := (one_mul _).symm
      _ < q₁ * q₂ ^ a := Nat.mul_lt_mul_of_pos_right hq₁.one_lt (Nat.pow_pos hq₂.pos)
  have h2_not_max : ∀ i ≤ a, q₁ * q₂ ^ i < q₁ * q₂ ^ a ↔ i < a := fun i hi => by
    constructor
    · intro hlt
      by_contra hge
      have hieq : i = a := by omega
      rw [hieq] at hlt; omega
    · intro hlt
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq₂.one_lt hlt) hq₁.pos
  refine ⟨?_, ?_, ?_⟩
  · intro hq₂M
    rw [finsetBlocks_eq_one_add_card_gapSet M hm_ne]
    by_cases hq₁_le : q₁ ≤ M * q₂ ^ a
    · rw [if_pos hq₁_le, hcard_split (fun _ => False) (fun _ => False)]
      · simp
      · intro i hi
        rw [hgap_iff i hi _ (Or.inl rfl)]
        simp only [iff_false, not_and]
        intro _ h1 h2
        by_cases hia : i < a
        · have := h1 (i + 1) (by omega) (Nat.pow_lt_pow_right hq₂.one_lt (by omega))
          rw [pow_succ'] at this
          have := Nat.mul_le_mul_right (q₂ ^ i) hq₂M
          omega
        · have hieq : i = a := by omega
          rw [hieq] at h1 h2
          by_cases hgt : q₂ ^ a < q₁
          · have := h2 0 (Nat.zero_le a) (by simpa using hgt)
            simp at this; omega
          · have hlow : ∃ t ≤ a, q₁ * q₂ ^ t ≤ q₂ ^ a ∧ q₂ ^ a < q₁ * q₂ ^ (t + 1) := by
              have hne_s :
                  ((Finset.range (a + 1)).filter (fun t => q₁ * q₂ ^ t ≤ q₂ ^ a)).Nonempty :=
                ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp; omega⟩⟩
              set t := ((Finset.range (a + 1)).filter (fun t => q₁ * q₂ ^ t ≤ q₂ ^ a)).max' hne_s
              have ht := Finset.mem_filter.mp (Finset.max'_mem _ hne_s)
              have ht2 : q₁ * q₂ ^ t ≤ q₂ ^ a := ht.2
              have ht_lt : t < a := by
                have hta : t ≤ a := by have := Finset.mem_range.mp ht.1; omega
                by_contra hge
                have hteq : t = a := by omega
                rw [hteq] at ht2
                have := h1_not_max a le_rfl; omega
              refine ⟨t, by omega, ht2, ?_⟩
              by_contra hle'
              have hle'' : q₁ * q₂ ^ (t + 1) ≤ q₂ ^ a := by omega
              have hmem1 : t + 1 ∈ {u ∈ Finset.range (a + 1) | q₁ * q₂ ^ u ≤ q₂ ^ a} :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle''⟩
              have hmax1 : t + 1 ≤ t := Finset.le_max' _ (t + 1) hmem1
              omega
            obtain ⟨t, hta, htle, htgt⟩ := hlow
            have ht1_le : t + 1 ≤ a := by
              by_contra hge
              have hteq : t = a := by omega
              rw [hteq] at htle
              have := h1_not_max a le_rfl; omega
            have := h2 (t + 1) ht1_le htgt
            have hleM : q₁ * q₂ ^ (t + 1) ≤ M * q₂ ^ a :=
              calc q₁ * q₂ ^ (t + 1) = q₁ * q₂ ^ t * q₂ := by rw [pow_succ, ← mul_assoc]
                _ ≤ q₂ ^ a * M := Nat.mul_le_mul htle hq₂M
                _ = M * q₂ ^ a := mul_comm _ _
            omega
      · intro i hi
        rw [hgap_iff i hi _ (Or.inr rfl), h2_not_max i hi]
        simp only [iff_false, not_and]
        intro hia _ h2
        have := h2 (i + 1) (by omega)
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq₂.one_lt (by omega)) hq₁.pos)
        have hleM : q₁ * q₂ ^ (i + 1) ≤ M * (q₁ * q₂ ^ i) := by
          rw [pow_succ', ← mul_left_comm]; exact Nat.mul_le_mul_right _ hq₂M
        omega
    · rw [if_neg hq₁_le, hcard_split (fun i => i = a) (fun _ => False)]
      · have hfilt : (Finset.range (a + 1)).filter (fun i => i = a) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        rw [hfilt]; simp
      · intro i hi
        rw [hgap_iff i hi _ (Or.inl rfl)]
        constructor
        · rintro ⟨_, h1, _⟩
          by_contra hne_a
          have := h1 (i + 1) (by omega) (Nat.pow_lt_pow_right hq₂.one_lt (by omega))
          rw [pow_succ'] at this
          nlinarith [Nat.pow_pos hq₂.pos (n := i)]
        · intro hieq
          rw [hieq]
          refine ⟨h1_not_max a le_rfl, fun t ht hlt => ?_, fun t _ _ => ?_⟩
          · exact absurd (Nat.pow_le_pow_right hq₂.pos ht) (not_le.mpr hlt)
          · calc M * q₂ ^ a < q₁ := by omega
              _ = q₁ * 1 := (mul_one _).symm
              _ ≤ q₁ * q₂ ^ t := Nat.mul_le_mul_left q₁ (Nat.one_le_pow t q₂ hq₂.pos)
      · intro i hi
        rw [hgap_iff i hi _ (Or.inr rfl), h2_not_max i hi]
        simp only [iff_false, not_and]
        intro hia _ h2
        have := h2 (i + 1) (by omega)
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq₂.one_lt (by omega)) hq₁.pos)
        have hleM : q₁ * q₂ ^ (i + 1) ≤ M * (q₁ * q₂ ^ i) := by
          rw [pow_succ', ← mul_left_comm]; exact Nat.mul_le_mul_right _ hq₂M
        omega
  · intro hMq₂ hq₁_gt
    rw [finsetBlocks_eq_one_add_card_gapSet M hm_ne]
    have hP : ∀ i ≤ a, q₂ ^ i ∈ gapSet M m.divisors ↔ (i < a ∨ M * q₂ ^ a < q₁) := by
      intro i hi
      rw [hgap_iff i hi _ (Or.inl rfl)]
      constructor
      · rintro ⟨_, _, h2⟩
        by_cases hia : i < a
        · exact Or.inl hia
        · have hieq : i = a := by omega
          rw [hieq] at h2
          exact Or.inr (by simpa using h2 0 (Nat.zero_le a) (by simpa using hq₁_gt))
      · intro hcond
        refine ⟨h1_not_max i hi, fun t _ hlt => ?_, fun t _ _ => ?_⟩
        · have hit : i + 1 ≤ t := (Nat.pow_lt_pow_iff_right hq₂.one_lt).mp hlt
          calc M * q₂ ^ i < q₂ * q₂ ^ i := Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)
            _ = q₂ ^ (i + 1) := (pow_succ' q₂ i).symm
            _ ≤ q₂ ^ t := Nat.pow_le_pow_right hq₂.pos hit
        · have h1t : 1 ≤ q₂ ^ t := Nat.one_le_pow t q₂ hq₂.pos
          rcases hcond with hia | hgt
          · have hlt_a : M * q₂ ^ i < q₂ ^ a :=
              calc M * q₂ ^ i < q₂ * q₂ ^ i :=
                    Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)
                _ = q₂ ^ (i + 1) := (pow_succ' q₂ i).symm
                _ ≤ q₂ ^ a := Nat.pow_le_pow_right hq₂.pos (by omega)
            nlinarith
          · have hia_le : q₂ ^ i ≤ q₂ ^ a := Nat.pow_le_pow_right hq₂.pos hi
            nlinarith
    have hQ : ∀ i ≤ a, q₁ * q₂ ^ i ∈ gapSet M m.divisors ↔ i < a := by
      intro i hi
      rw [hgap_iff i hi _ (Or.inr rfl), h2_not_max i hi]
      refine ⟨fun h => h.1, fun hia => ⟨hia, fun t ht hlt => ?_, fun t _ hlt => ?_⟩⟩
      · exfalso
        have : q₂ ^ t ≤ q₂ ^ a := Nat.pow_le_pow_right hq₂.pos ht
        have : 1 ≤ q₂ ^ i := Nat.one_le_pow i q₂ hq₂.pos
        nlinarith
      · have hit : i + 1 ≤ t :=
          (Nat.pow_lt_pow_iff_right hq₂.one_lt).mp (lt_of_mul_lt_mul_left hlt (Nat.zero_le q₁))
        calc M * (q₁ * q₂ ^ i) = q₁ * (M * q₂ ^ i) := by ring
          _ < q₁ * (q₂ * q₂ ^ i) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)) hq₁.pos
          _ = q₁ * q₂ ^ (i + 1) := by rw [pow_succ']
          _ ≤ q₁ * q₂ ^ t := Nat.mul_le_mul_left q₁ (Nat.pow_le_pow_right hq₂.pos hit)
    rw [hcard_split _ _ hP hQ]
    have hfiltQ : (Finset.range (a + 1)).filter (fun i => i < a) = Finset.range a := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    by_cases hle : q₁ ≤ M * q₂ ^ a
    · have hnot : ¬ M * q₂ ^ a < q₁ := by omega
      simp only [if_pos hle, hnot, or_false, hfiltQ, Finset.card_range]
      omega
    · have hgt : M * q₂ ^ a < q₁ := by omega
      have hfiltP : (Finset.range (a + 1)).filter (fun i => i < a ∨ M * q₂ ^ a < q₁) =
          Finset.range (a + 1) := by
        ext i; simp [hgt]
      simp only [if_neg hle, hfiltP, hfiltQ, Finset.card_range]
      omega
  · intro j hja hMq₂ hlo hhi
    rw [finsetBlocks_eq_one_add_card_gapSet M hm_ne]
    have hP : ∀ i ≤ a, q₂ ^ i ∈ gapSet M m.divisors ↔ (i < j ∨ M * q₂ ^ j < q₁) := by
      intro i hi
      rw [hgap_iff i hi _ (Or.inl rfl)]
      have h1_all : ∀ t ≤ a, q₂ ^ i < q₂ ^ t → M * q₂ ^ i < q₂ ^ t := fun t _ hlt => by
        have hit : i + 1 ≤ t := (Nat.pow_lt_pow_iff_right hq₂.one_lt).mp hlt
        calc M * q₂ ^ i < q₂ * q₂ ^ i := Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)
          _ = q₂ ^ (i + 1) := (pow_succ' q₂ i).symm
          _ ≤ q₂ ^ t := Nat.pow_le_pow_right hq₂.pos hit
      constructor
      · rintro ⟨_, _, h2⟩
        by_cases hij : i < j
        · exact Or.inl hij
        · right
          have ht_le : i - j ≤ a := by omega
          have hlt_t : q₂ ^ i < q₁ * q₂ ^ (i - j) := by
            conv_lhs => rw [show i = j + (i - j) by omega, pow_add]
            exact Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos hq₂.pos)
          have hgt_t := h2 (i - j) ht_le hlt_t
          have hrew : M * q₂ ^ i = M * q₂ ^ j * q₂ ^ (i - j) := by
            conv_lhs => rw [show i = j + (i - j) by omega, pow_add, ← mul_assoc]
          rw [hrew] at hgt_t
          exact lt_of_mul_lt_mul_right hgt_t (Nat.zero_le _)
      · intro hcond
        refine ⟨h1_not_max i hi, h1_all, fun t _ hlt => ?_⟩
        by_cases hij : i < j + t
        · calc M * q₂ ^ i < q₂ * q₂ ^ i :=
                Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)
            _ = q₂ ^ (i + 1) := (pow_succ' q₂ i).symm
            _ ≤ q₂ ^ (j + t) := Nat.pow_le_pow_right hq₂.pos (by omega)
            _ = q₂ ^ j * q₂ ^ t := pow_add q₂ j t
            _ < q₁ * q₂ ^ t := Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos hq₂.pos)
        · have hieq : i = j + t := by
            by_contra hne_i
            have hge : j + 1 + t ≤ i := by omega
            have : q₁ * q₂ ^ t < q₂ ^ (j + 1) * q₂ ^ t :=
              Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos hq₂.pos)
            rw [← pow_add] at this
            have := le_trans this.le (Nat.pow_le_pow_right hq₂.pos hge)
            omega
          rcases hcond with hij' | hMgt
          · omega
          · rw [hieq, pow_add, ← mul_assoc]
            exact Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos hq₂.pos)
    have hQ : ∀ i ≤ a, q₁ * q₂ ^ i ∈ gapSet M m.divisors ↔
        i < a ∧ (a ≤ i + j ∨ M * q₁ < q₂ ^ (j + 1)) := by
      intro i hi
      rw [hgap_iff i hi _ (Or.inr rfl), h2_not_max i hi]
      have h2_all : ∀ t ≤ a, q₁ * q₂ ^ i < q₁ * q₂ ^ t → M * (q₁ * q₂ ^ i) < q₁ * q₂ ^ t :=
        fun t _ hlt => by
          have hit : i + 1 ≤ t :=
            (Nat.pow_lt_pow_iff_right hq₂.one_lt).mp (lt_of_mul_lt_mul_left hlt (Nat.zero_le q₁))
          calc M * (q₁ * q₂ ^ i) = q₁ * (M * q₂ ^ i) := by ring
            _ < q₁ * (q₂ * q₂ ^ i) := Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_right hMq₂ (Nat.pow_pos hq₂.pos)) hq₁.pos
            _ = q₁ * q₂ ^ (i + 1) := by rw [pow_succ']
            _ ≤ q₁ * q₂ ^ t := Nat.mul_le_mul_left q₁ (Nat.pow_le_pow_right hq₂.pos hit)
      constructor
      · rintro ⟨hia, h1, _⟩
        refine ⟨hia, ?_⟩
        by_cases hge : a ≤ i + j
        · exact Or.inl hge
        · right
          have hlt_t : q₁ * q₂ ^ i < q₂ ^ (j + 1 + i) := by
            rw [pow_add]
            exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos hq₂.pos)
          have hgt_t := h1 (j + 1 + i) (by omega) hlt_t
          rw [pow_add, ← mul_assoc] at hgt_t
          exact lt_of_mul_lt_mul_right hgt_t (Nat.zero_le _)
      · rintro ⟨hia, hcond⟩
        refine ⟨hia, fun t ht hlt => ?_, h2_all⟩
        have ht_ge : j + 1 + i ≤ t := by
          by_contra hlt'
          have hle_t : q₂ ^ t ≤ q₂ ^ (j + i) := Nat.pow_le_pow_right hq₂.pos (by omega)
          rw [pow_add] at hle_t
          have : q₂ ^ j * q₂ ^ i < q₁ * q₂ ^ i :=
            Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos hq₂.pos)
          omega
        rcases hcond with hge | hMgt
        · omega
        · calc M * (q₁ * q₂ ^ i) = M * q₁ * q₂ ^ i := (mul_assoc _ _ _).symm
            _ < q₂ ^ (j + 1) * q₂ ^ i :=
              Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos hq₂.pos)
            _ = q₂ ^ (j + 1 + i) := (pow_add _ _ _).symm
            _ ≤ q₂ ^ t := Nat.pow_le_pow_right hq₂.pos ht_ge
    rw [hcard_split _ _ hP hQ]
    have hcard_lt : ((Finset.range (a + 1)).filter (fun i => i < j)).card = j := by
      have heq : (Finset.range (a + 1)).filter (fun i => i < j) = Finset.range j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [heq, Finset.card_range]
    have hcard_hi : ((Finset.range (a + 1)).filter (fun i => i < a ∧ a ≤ i + j)).card = j := by
      have heq : (Finset.range (a + 1)).filter (fun i => i < a ∧ a ≤ i + j) =
          Finset.Ico (a - j) a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [heq, Nat.card_Ico]; omega
    have hcard_a : ((Finset.range (a + 1)).filter (fun i => i < a)).card = a := by
      have heq : (Finset.range (a + 1)).filter (fun i => i < a) = Finset.range a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [heq, Finset.card_range]
    by_cases hc1 : q₁ ≤ M * q₂ ^ j <;> by_cases hc2 : q₂ ^ (j + 1) ≤ M * q₁
    · have hn1 : ¬ M * q₂ ^ j < q₁ := by omega
      have hn2 : ¬ M * q₁ < q₂ ^ (j + 1) := by omega
      simp only [if_pos hc1, if_pos hc2, hn1, hn2, or_false, hcard_lt, hcard_hi]; omega
    · have hn1 : ¬ M * q₂ ^ j < q₁ := by omega
      have hp2 : M * q₁ < q₂ ^ (j + 1) := by omega
      simp only [if_pos hc1, if_neg hc2, hn1, hp2, or_false, or_true, and_true, hcard_lt, hcard_a]
      omega
    · have hp1 : M * q₂ ^ j < q₁ := by omega
      have hn2 : ¬ M * q₁ < q₂ ^ (j + 1) := by omega
      simp only [if_neg hc1, if_pos hc2, hp1, hn2, or_true, or_false, Finset.filter_true,
        Finset.card_range, hcard_hi]
      omega
    · have hp1 : M * q₂ ^ j < q₁ := by omega
      have hp2 : M * q₁ < q₂ ^ (j + 1) := by omega
      simp only [if_neg hc1, if_neg hc2, hp1, hp2, or_true, and_true, Finset.filter_true,
        Finset.card_range, hcard_a]
      omega

/-- Unconditional proof of Hoft's Conjecture (2) on OEIS A400412: `T(2 * p, k) = 0` for every prime
`p` and every even `k` with `4 ≤ k < p`, including the open value `T(10, 4) = 0`. -/
theorem hoft_conjecture_two :
    (∀ p k : ℕ, p.Prime → Even k → 4 ≤ k → k < p → T (2 * p) k = 0) ∧
    T 10 4 = 0 := by
  have hmain : ∀ p k : ℕ, p.Prime → Even k → 4 ≤ k → k < p → T (2 * p) k = 0 := by
    intro p k hp hkev hk4 hkp
    apply T_eq_zero_of_empty
    ext v
    simp only [TSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hvn hvk
    obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hv
    rw [oddDivisorCount_two_pow_mul e hm] at hvn
    rw [twoDenseBlocks_two_pow_mul e hm] at hvk
    set M := 2 ^ (e + 1)
    have hM2 : 2 ≤ M := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ e + 1)
    rcases odd_divisors_card_eq_two_mul_prime hm hp hvn with
      ⟨q, hq, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, _, _, hne, rfl⟩
    · rw [finsetBlocks_prime_pow M hq] at hvk
      split_ifs at hvk <;> omega
    · have ha : 1 ≤ p - 1 := by omega
      obtain ⟨hcase1, hcase2, hcase3⟩ :=
        finsetBlocks_prime_mul_prime_pow M hM2 hq₁ hq₂ hne ha
      by_cases hq₂M : q₂ ≤ M
      · rw [hcase1 hq₂M] at hvk
        split_ifs at hvk <;> omega
      · have hMq₂ : M < q₂ := by omega
        by_cases hgt : q₂ ^ (p - 1) < q₁
        · rw [hcase2 hMq₂ hgt] at hvk
          split_ifs at hvk <;> omega
        · have hne_pow : ∀ i : ℕ, q₁ ≠ q₂ ^ i := by
            intro i heq
            cases i with
            | zero => rw [pow_zero] at heq; exact hq₁.one_lt.ne' heq
            | succ i' =>
              have : q₂ ∣ q₁ := ⟨q₂ ^ i', by rw [heq, pow_succ']⟩
              exact hne ((hq₁.eq_one_or_self_of_dvd q₂ this).resolve_left hq₂.one_lt.ne').symm
          set j := Nat.log q₂ q₁
          have hj_lt : j < p - 1 := by
            by_contra hge
            have := Nat.pow_le_of_le_log hq₁.ne_zero (show p - 1 ≤ j by omega)
            exact (hne_pow (p - 1)) (by omega)
          have hlo : q₂ ^ j < q₁ :=
            lt_of_le_of_ne (Nat.pow_log_le_self q₂ hq₁.ne_zero) (hne_pow j).symm
          have hhi : q₁ < q₂ ^ (j + 1) := Nat.lt_pow_succ_log_self hq₂.one_lt q₁
          rw [hcase3 j hj_lt hMq₂ hlo hhi] at hvk
          rcases hkev with ⟨t, rfl⟩
          split_ifs at hvk <;> omega
  exact ⟨hmain, by simpa using hmain 5 4 (by norm_num) ⟨2, rfl⟩ (by omega) (by omega)⟩

/-- Complete characterization of the positive support of row `2 * p` and unconditional proof of
Hoft's Conjecture (1) on row `2 * p` for every prime `p` and every `1 ≤ k ≤ 2 * p`. -/
theorem twice_prime_support_and_odd (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hk2p : k ≤ 2 * p) :
    (0 < T (2 * p) k ↔ k = 1 ∨ k = 2 ∨ (Odd k ∧ k < p) ∨ p ≤ k) ∧
    (3 ≤ k → 0 < T (2 * p) k → Odd (T (2 * p) k)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have ha : 1 ≤ p - 1 := by omega
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have hmk_odd_cand : ∀ {q₁ q₂ : ℕ}, q₁.Prime → q₂.Prime → 3 ≤ q₁ → 3 ≤ q₂ → q₁ ≠ q₂ →
      q₁ * q₂ ^ (p - 1) ∈ TSet (2 * p) (finsetBlocks 2 (q₁ * q₂ ^ (p - 1)).divisors) := by
    intro q₁ q₂ hq₁ hq₂ hq₁3 hq₂3 hne
    have hm : Odd (q₁ * q₂ ^ (p - 1)) :=
      (hq₁.odd_of_ne_two (by omega)).mul (Odd.pow (hq₂.odd_of_ne_two (by omega)))
    have hcop : Nat.Coprime q₁ (q₂ ^ (p - 1)) :=
      ((Nat.coprime_primes hq₁ hq₂).mpr hne).pow_right _
    refine ⟨hm.pos, ?_, twoDenseBlocks_eq_finsetBlocks _⟩
    rw [oddDivisorCount_odd hm, hcop.card_divisors_mul, hq₁.divisors,
      Finset.card_pair hq₁.one_lt.ne, Nat.divisors_prime_pow hq₂, Finset.card_map,
      Finset.card_range]
    omega
  have hodd_3_2j1 : ∀ j : ℕ, 1 ≤ j → j < p - 1 →
      ∃ v ∈ TSet (2 * p) (2 * j + 1), v < 2 * 3 ^ (p - 1 + j) := by
    intro j hj1 hjp
    obtain ⟨q₁, hq₁, hlo2, hhi2⟩ := exists_prime_in_three_pow_interval j hj1
    have hq₁_gt3 : 3 < q₁ := by
      have : 9 ≤ 3 ^ (j + 1) :=
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hne : q₁ ≠ 3 := by omega
    have hlo : 3 ^ j < q₁ := by rw [pow_succ'] at hlo2; omega
    have hhi : q₁ < 3 ^ (j + 1) := by rw [pow_succ'] at hlo2 ⊢; omega
    have hblk : finsetBlocks 2 (q₁ * 3 ^ (p - 1)).divisors = 2 * j + 1 := by
      rw [(finsetBlocks_prime_mul_prime_pow 2 le_rfl hq₁ h3p hne ha).2.2 j hjp (by omega) hlo hhi,
        if_pos (by omega), if_pos (by omega)]
    refine ⟨q₁ * 3 ^ (p - 1), hblk ▸ hmk_odd_cand hq₁ h3p (by omega) le_rfl hne, ?_⟩
    calc
      q₁ * 3 ^ (p - 1) < 2 * 3 ^ j * 3 ^ (p - 1) :=
        Nat.mul_lt_mul_of_pos_right hhi2 (by positivity)
      _ = 2 * 3 ^ (p - 1 + j) := by rw [pow_add]; ring
  have hodd_5_pr : ∀ r : ℕ, 1 ≤ r → r ≤ p - 1 →
      ∃ v ∈ TSet (2 * p) (p + r), v < 5 ^ (p - 1 + r) := by
    intro r hr1 hrp
    by_cases hr_one : r = 1
    · subst hr_one
      have hblk : finsetBlocks 2 (3 * 5 ^ (p - 1)).divisors = p + 1 := by
        rw [(finsetBlocks_prime_mul_prime_pow 2 le_rfl h3p h5p (by omega) ha).2.2 0 (by omega)
          (by omega) (by norm_num) (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
        omega
      refine ⟨3 * 5 ^ (p - 1), hblk ▸ hmk_odd_cand h3p h5p le_rfl (by omega) (by omega), ?_⟩
      rw [pow_add, pow_one, mul_comm (5 ^ (p - 1)) 5]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    · have hr2 : 2 ≤ r := by omega
      set B := 5 ^ r / 2
      have hB_pos : B ≠ 0 := by
        have : 25 ≤ 5 ^ r :=
          calc 25 = 5 ^ 2 := by norm_num
            _ ≤ 5 ^ r := Nat.pow_le_pow_right (by omega) hr2
        omega
      obtain ⟨q₁, hq₁, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul B hB_pos
      have h5r_odd : Odd (5 ^ r) := Odd.pow ⟨2, by ring⟩
      have h2B : 2 * B + 1 = 5 ^ r := by
        rcases h5r_odd with ⟨t, ht⟩; omega
      have hq_lt : q₁ < 5 ^ r := by omega
      have h2q_gt : 5 ^ r ≤ 2 * q₁ := by omega
      have hq_gt_prev : 2 * 5 ^ (r - 1) < q₁ := by
        have h5split : 5 ^ r = 5 * 5 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        have : 1 ≤ 5 ^ (r - 1) := Nat.one_le_pow _ 5 (by omega)
        omega
      have hq_gt5 : 5 < q₁ := by
        have : 5 ≤ 5 ^ (r - 1) := le_self_pow₀ (by norm_num) (by omega)
        omega
      have hlo_r : 5 ^ (r - 1) < q₁ := lt_of_le_of_lt
        (le_mul_of_one_le_left (Nat.zero_le _) (by omega)) hq_gt_prev
      have hhi_r : q₁ < 5 ^ (r - 1 + 1) := by rwa [show r - 1 + 1 = r by omega]
      have h2q_r : 5 ^ (r - 1 + 1) ≤ 2 * q₁ := by rwa [show r - 1 + 1 = r by omega]
      have hblk : finsetBlocks 2 (q₁ * 5 ^ (p - 1)).divisors = p + r := by
        rw [(finsetBlocks_prime_mul_prime_pow 2 le_rfl hq₁ h5p (by omega) ha).2.2 (r - 1)
          (by omega) (by omega) hlo_r hhi_r, if_neg (by omega), if_pos h2q_r]
        omega
      refine ⟨q₁ * 5 ^ (p - 1), hblk ▸ hmk_odd_cand hq₁ h5p (by omega) (by omega) (by omega), ?_⟩
      calc
        q₁ * 5 ^ (p - 1) < 5 ^ r * 5 ^ (p - 1) :=
          Nat.mul_lt_mul_of_pos_right hq_lt (by positivity)
        _ = 5 ^ (p - 1 + r) := by rw [pow_add, mul_comm (5 ^ r)]
  have hodd_2p : 3 ^ (2 * p - 1) ∈ TSet (2 * p) (2 * p) := by
    have hm : Odd (3 ^ (2 * p - 1)) := Odd.pow odd_three
    refine ⟨hm.pos, ?_, ?_⟩
    · rw [oddDivisorCount_odd hm, Nat.divisors_prime_pow h3p, Finset.card_map, Finset.card_range]
      omega
    · rw [twoDenseBlocks_eq_finsetBlocks, finsetBlocks_prime_pow 2 h3p, if_neg (by omega)]
      omega
  have hsupp : 0 < T (2 * p) k ↔ k = 1 ∨ k = 2 ∨ (Odd k ∧ k < p) ∨ p ≤ k := by
    constructor
    · intro hpos
      by_contra hnot
      have hk_ge4 : 4 ≤ k := by
        rcases eq_or_lt_of_le hk1 with rfl | h2
        · exfalso; exact hnot (Or.inl rfl)
        · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | h3
          · exfalso; exact hnot (Or.inr (Or.inl rfl))
          · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | h4
            · exfalso
              by_cases h3p' : 3 < p
              · exact hnot (Or.inr (Or.inr (Or.inl ⟨odd_three, h3p'⟩)))
              · exact hnot (Or.inr (Or.inr (Or.inr (by omega))))
            · exact h4
      have hkp : k < p := by omega
      have hkev : Even k :=
        Nat.not_odd_iff_even.mp (fun ho => hnot (Or.inr (Or.inr (Or.inl ⟨ho, hkp⟩))))
      have hz := hoft_conjecture_two.1 p k hp hkev hk_ge4 hkp
      omega
    · rintro (rfl | rfl | ⟨hkodd, hkp⟩ | hpk)
      · exact (col1_and_col2_classification.2.1 (2 * p) (by omega)).2.1
      · exact (col1_and_col2_classification.2.2.2 (2 * p) (by omega) ⟨p, two_mul p⟩).1
      · rcases hkodd with ⟨j, rfl⟩
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
        · exact (col1_and_col2_classification.2.1 (2 * p) (by omega)).2.1
        · obtain ⟨v, hv, _⟩ := hodd_3_2j1 j hj1 (by omega)
          exact T_pos_iff.mpr ⟨v, hv⟩
      · rcases eq_or_lt_of_le hpk with rfl | hgt
        · rcases eq_or_lt_of_le hp2 with rfl | hp3
          · exact (col1_and_col2_classification.2.2.2 4 (by omega) ⟨2, rfl⟩).1
          · rcases hp.odd_of_ne_two (by omega) with ⟨j, rfl⟩
            obtain ⟨v, hv, _⟩ := hodd_3_2j1 j (by omega) (by omega)
            exact T_pos_iff.mpr ⟨v, hv⟩
        · rcases eq_or_lt_of_le hk2p with rfl | hlt2p
          · exact T_pos_iff.mpr ⟨_, hodd_2p⟩
          · obtain ⟨v, hv, _⟩ := hodd_5_pr (k - p) (by omega) (by omega)
            rw [show p + (k - p) = k by omega] at hv
            exact T_pos_iff.mpr ⟨v, hv⟩
  refine ⟨hsupp, ?_⟩
  intro hk3 hpos
  have hTmem := T_mem_of_nonempty (T_pos_iff.mp hpos)
  by_contra hnot_odd
  obtain ⟨e, m, hm, hTeq⟩ := exists_eq_two_pow_mul_odd hTmem.1
  have he1 : 1 ≤ e := by
    by_contra he0
    have hez : e = 0 := by omega
    rw [hez, pow_zero, one_mul] at hTeq
    exact hnot_odd (hTeq ▸ hm)
  have hvn : m.divisors.card = 2 * p := by
    have := hTmem.2.1; rwa [hTeq, oddDivisorCount_two_pow_mul e hm] at this
  have hvk : finsetBlocks (2 ^ (e + 1)) m.divisors = k := by
    have := hTmem.2.2; rwa [hTeq, twoDenseBlocks_two_pow_mul e hm] at this
  set M := 2 ^ (e + 1)
  have hM4 : 4 ≤ M :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2e2 : 2 ≤ 2 ^ e := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) he1
  have hM_eq : M = 2 * 2 ^ e := by simp only [M, pow_succ']
  have h4_3_lt_5 : ∀ s : ℕ, 4 * 3 ^ (p - 1 + s) ≤ 5 ^ (p + s) := fun s =>
    calc
      4 * 3 ^ (p - 1 + s) ≤ 5 * 5 ^ (p - 1 + s) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = 5 ^ (p + s) := by rw [show p + s = (p - 1 + s) + 1 by omega, pow_succ']
  rcases odd_divisors_card_eq_two_mul_prime hm hp hvn with
    ⟨q, hq, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, _, _, hne, rfl⟩
  · rw [finsetBlocks_prime_pow M hq] at hvk
    by_cases hqM : q ≤ M
    · rw [if_pos hqM] at hvk; omega
    · rw [if_neg hqM] at hvk
      have hk_eq : k = 2 * p := by omega
      subst hk_eq
      have hle := T_le_of_mem hodd_2p
      have hq5 : 5 ≤ q := by omega
      have hlt : 3 ^ (2 * p - 1) < 2 ^ e * q ^ (2 * p - 1) :=
        lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by omega))
          (le_mul_of_one_le_left (by positivity) (by omega))
      omega
  · obtain ⟨hc1, hc2, hc3⟩ := finsetBlocks_prime_mul_prime_pow M (by omega) hq₁ hq₂ hne ha
    by_cases hq₂M : q₂ ≤ M
    · rw [hc1 hq₂M] at hvk
      split_ifs at hvk <;> omega
    · have hq₂5 : 5 ≤ q₂ := by omega
      by_cases hgt : q₂ ^ (p - 1) < q₁
      · rw [hc2 (by omega) hgt] at hvk
        by_cases hleM : q₁ ≤ M * q₂ ^ (p - 1)
        · rw [if_pos hleM] at hvk
          have hk_eq : k = p + (p - 1) := by omega
          obtain ⟨v, hv, hv_lt⟩ := hodd_5_pr (p - 1) ha le_rfl
          rw [← hk_eq] at hv
          have hTle := T_le_of_mem hv
          have h5_le : 5 ^ (p - 1) ≤ q₂ ^ (p - 1) := Nat.pow_le_pow_left hq₂5 _
          have hv_big : 5 ^ (p - 1 + (p - 1)) < 2 ^ e * (q₁ * q₂ ^ (p - 1)) := by
            rw [pow_add]
            have : 5 ^ (p - 1) * 5 ^ (p - 1) ≤ q₂ ^ (p - 1) * q₂ ^ (p - 1) :=
              Nat.mul_le_mul h5_le h5_le
            have : q₂ ^ (p - 1) * q₂ ^ (p - 1) < q₁ * q₂ ^ (p - 1) :=
              Nat.mul_lt_mul_of_pos_right hgt (by positivity)
            nlinarith
          omega
        · rw [if_neg hleM] at hvk
          have hk_eq : k = 2 * p := by omega
          subst hk_eq
          have hTle := T_le_of_mem hodd_2p
          have h5_le : 5 ^ (p - 1) ≤ q₂ ^ (p - 1) := Nat.pow_le_pow_left hq₂5 _
          have h3_le : 3 ^ (p - 1) ≤ 5 ^ (p - 1) := Nat.pow_le_pow_left (by omega) _
          have hbig : 3 ^ (2 * p - 1) < 2 ^ e * (q₁ * q₂ ^ (p - 1)) := by
            have hsplit : 3 ^ (2 * p - 1) = 3 * (3 ^ (p - 1) * 3 ^ (p - 1)) := by
              rw [← pow_add, ← pow_succ', show p - 1 + (p - 1) + 1 = 2 * p - 1 by omega]
            have hq₁_gt : 4 * 5 ^ (p - 1) < q₁ :=
              lt_of_le_of_lt (Nat.mul_le_mul hM4 h5_le) (by omega)
            have h1 : 3 * (3 ^ (p - 1) * 3 ^ (p - 1)) ≤ 4 * 5 ^ (p - 1) * q₂ ^ (p - 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul h3_le (le_trans h3_le h5_le))
            have h2 : 4 * 5 ^ (p - 1) * q₂ ^ (p - 1) < q₁ * q₂ ^ (p - 1) :=
              Nat.mul_lt_mul_of_pos_right hq₁_gt (Nat.pow_pos hq₂.pos)
            have h3 : q₁ * q₂ ^ (p - 1) ≤ 2 ^ e * (q₁ * q₂ ^ (p - 1)) :=
              le_mul_of_one_le_left (Nat.zero_le _) (by omega)
            omega
          omega
      · have hne_pow : ∀ i : ℕ, q₁ ≠ q₂ ^ i := by
          intro i heq
          cases i with
          | zero => rw [pow_zero] at heq; exact hq₁.one_lt.ne' heq
          | succ i' =>
            have : q₂ ∣ q₁ := ⟨q₂ ^ i', by rw [heq, pow_succ']⟩
            exact hne ((hq₁.eq_one_or_self_of_dvd q₂ this).resolve_left hq₂.one_lt.ne').symm
        set j := Nat.log q₂ q₁
        have hj_lt : j < p - 1 := by
          by_contra hge
          have := Nat.pow_le_of_le_log hq₁.ne_zero (show p - 1 ≤ j by omega)
          exact (hne_pow (p - 1)) (by omega)
        have hlo : q₂ ^ j < q₁ :=
          lt_of_le_of_ne (Nat.pow_log_le_self q₂ hq₁.ne_zero) (hne_pow j).symm
        have hhi : q₁ < q₂ ^ (j + 1) := Nat.lt_pow_succ_log_self hq₂.one_lt q₁
        rw [hc3 j hj_lt (by omega) hlo hhi] at hvk
        by_cases h1 : q₁ ≤ M * q₂ ^ j <;> by_cases h2 : q₂ ^ (j + 1) ≤ M * q₁
        · rw [if_pos h1, if_pos h2] at hvk
          have hj1 : 1 ≤ j := by omega
          obtain ⟨v, hv, hv_lt⟩ := hodd_3_2j1 j hj1 hj_lt
          rw [hvk] at hv
          have hTle := T_le_of_mem hv
          have h5_pj : 5 ^ (p + j) ≤ q₂ ^ (p + j) := Nat.pow_le_pow_left hq₂5 _
          have h2v_ge : q₂ ^ (p + j) ≤ 2 * (2 ^ e * (q₁ * q₂ ^ (p - 1))) := by
            calc
              q₂ ^ (p + j) = q₂ ^ (j + 1) * q₂ ^ (p - 1) := by
                rw [← pow_add, show j + 1 + (p - 1) = p + j by omega]
              _ ≤ (M * q₁) * q₂ ^ (p - 1) := Nat.mul_le_mul_right _ h2
              _ = 2 * (2 ^ e * (q₁ * q₂ ^ (p - 1))) := by rw [hM_eq]; ring
          have := h4_3_lt_5 j
          omega
        · rw [if_pos h1, if_neg h2] at hvk
          by_cases hj0 : j = 0
          · have hk_eq : k = p := by omega
            have hp3 : 3 ≤ p := by omega
            have hq₂13 : 13 ≤ q₂ := by
              rw [hj0, zero_add, pow_one] at h2
              have h12 : 12 ≤ M * q₁ := Nat.mul_le_mul hM4 ‹3 ≤ q₁›
              omega
            rcases hp.odd_of_ne_two (by omega) with ⟨t, rfl⟩
            obtain ⟨v, hv, hv_lt⟩ := hodd_3_2j1 t (by omega) (by omega)
            rw [← hk_eq] at hv
            have hTle := T_le_of_mem hv
            have h27_lt_169 : 3 ^ (2 * t + 1 - 1 + t) < 13 ^ (2 * t + 1 - 1) := by
              rw [show 2 * t + 1 - 1 + t = 3 * t by omega,
                show 2 * t + 1 - 1 = 2 * t by omega, pow_mul, pow_mul]
              exact Nat.pow_lt_pow_left (by norm_num : 3 ^ 3 < 13 ^ 2) (by omega)
            have h13_le : 13 ^ (2 * t + 1 - 1) ≤ q₂ ^ (2 * t + 1 - 1) :=
              Nat.pow_le_pow_left hq₂13 _
            have hge2 : 2 * q₂ ^ (2 * t + 1 - 1) ≤ 2 ^ e * (q₁ * q₂ ^ (2 * t + 1 - 1)) :=
              Nat.mul_le_mul h2e2 (le_mul_of_one_le_left (Nat.zero_le _) hq₁.pos)
            rw [hk_eq] at hTle hTeq
            rw [hTeq] at hTle
            omega
          · obtain ⟨v, hv, hv_lt⟩ := hodd_5_pr j (by omega) (by omega)
            rw [show p + j = k by omega] at hv
            have hTle := T_le_of_mem hv
            have h5_le : 5 ^ (p - 1 + j) ≤ q₂ ^ j * q₂ ^ (p - 1) := by
              rw [pow_add, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hq₂5 _)
                (Nat.pow_le_pow_left hq₂5 _)
            have hlt1 : q₂ ^ j * q₂ ^ (p - 1) < q₁ * q₂ ^ (p - 1) :=
              Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos hq₂.pos)
            have hle2 : q₁ * q₂ ^ (p - 1) ≤ 2 ^ e * (q₁ * q₂ ^ (p - 1)) :=
              le_mul_of_one_le_left (Nat.zero_le _) (by omega)
            omega
        · rw [if_neg h1, if_pos h2] at hvk
          obtain ⟨v, hv, hv_lt⟩ := hodd_5_pr (j + 1) (by omega) (by omega)
          rw [show p + (j + 1) = k by omega] at hv
          have hTle := T_le_of_mem hv
          have h5_le : 5 ^ (p - 1 + j) ≤ q₂ ^ j * q₂ ^ (p - 1) := by
            rw [pow_add, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hq₂5 _)
              (Nat.pow_le_pow_left hq₂5 _)
          have h8 : 8 * (q₂ ^ j * q₂ ^ (p - 1)) < 2 ^ e * (q₁ * q₂ ^ (p - 1)) := by
            have h1' : 4 * q₂ ^ j < q₁ :=
              lt_of_le_of_lt (Nat.mul_le_mul_right _ hM4) (by omega)
            calc 8 * (q₂ ^ j * q₂ ^ (p - 1)) = 2 * (4 * q₂ ^ j * q₂ ^ (p - 1)) := by ring
              _ < 2 * (q₁ * q₂ ^ (p - 1)) := Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_pos_right h1' (Nat.pow_pos hq₂.pos)) (by omega)
              _ ≤ 2 ^ e * (q₁ * q₂ ^ (p - 1)) := Nat.mul_le_mul_right _ h2e2
          have h5split : 5 ^ (p - 1 + (j + 1)) = 5 * 5 ^ (p - 1 + j) := by
            rw [show p - 1 + (j + 1) = (p - 1 + j) + 1 by omega, pow_succ']
          omega
        · rw [if_neg h1, if_neg h2] at hvk
          have hk_eq : k = 2 * p := by omega
          subst hk_eq
          have hTle := T_le_of_mem hodd_2p
          have hq₁5 : 5 ≤ q₁ := by
            have h4 : 4 ≤ M * q₂ ^ j := le_trans hM4
              (le_mul_of_one_le_right (Nat.zero_le M) (Nat.one_le_pow j q₂ hq₂.pos))
            omega
          have h9 : 9 ^ (p - 1) ≤ q₂ ^ (p - 1) := by
            have hq₂9 : 9 ≤ q₂ := by
              have h1' : 4 * q₂ ^ j < q₁ :=
                lt_of_le_of_lt (Nat.mul_le_mul_right _ hM4) (by omega)
              have h2' : 4 * q₁ < q₂ * q₂ ^ j := by
                rw [← pow_succ']
                exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hM4) (by omega)
              have h16 : 16 * q₂ ^ j < q₂ * q₂ ^ j := by omega
              have := lt_of_mul_lt_mul_right h16 (Nat.zero_le _)
              omega
            exact Nat.pow_le_pow_left hq₂9 _
          have hbig : 3 ^ (2 * p - 1) < 2 ^ e * (q₁ * q₂ ^ (p - 1)) := by
            have hsplit : 3 ^ (2 * p - 1) = 3 * 9 ^ (p - 1) := by
              rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_succ',
                show 2 * (p - 1) + 1 = 2 * p - 1 by omega]
            have h10 : 10 * q₂ ^ (p - 1) ≤ 2 ^ e * (q₁ * q₂ ^ (p - 1)) := by
              rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h2e2 hq₁5)
            omega
          omega






/-! ## Section 6: Quadratic Near-Resonance on Prime-Square Rows and Refutation of Conjecture (1) -/

private def oddTSet (n k : ℕ) : Set ℕ :=
  {v : ℕ | Odd v ∧ oddDivisorCount v = n ∧ twoDenseBlocks v = k}

private lemma oddT_eq_iff {n k v : ℕ} (hv : v ∈ oddTSet n k) :
    oddT n k = v ↔ ∀ w ∈ oddTSet n k, v ≤ w := by
  have hle : oddT n k ≤ v := Nat.sInf_le hv
  have hmem : oddT n k ∈ oddTSet n k := Nat.sInf_mem ⟨v, hv⟩
  exact ⟨fun h w hw => h ▸ Nat.sInf_le hw, fun h => le_antisymm hle (h _ hmem)⟩

private lemma pair_pow_inj {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) :
    Function.Injective (fun x : ℕ × ℕ => q₁ ^ x.1 * q₂ ^ x.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  have hnd12 : ¬ q₁ ∣ q₂ := fun h =>
    hne ((hq₂.eq_one_or_self_of_dvd q₁ h).resolve_left hq₁.one_lt.ne')
  have hnd21 : ¬ q₂ ∣ q₁ := fun h =>
    hne.symm ((hq₁.eq_one_or_self_of_dvd q₂ h).resolve_left hq₂.one_lt.ne')
  have hf1 := congrArg (fun n => n.factorization q₁) heq
  have hf2 := congrArg (fun n => n.factorization q₂) heq
  simp only [Nat.factorization_mul (pow_ne_zero _ hq₁.ne_zero) (pow_ne_zero _ hq₂.ne_zero),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hq₁.factorization_self, hq₂.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hnd12,
    Nat.factorization_eq_zero_of_not_dvd hnd21, mul_one, mul_zero, add_zero, zero_add] at hf1 hf2
  exact Prod.ext hf1 hf2

private lemma pair_mem_divisors_iff {q₁ q₂ a x : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) :
    x ∈ (q₁ ^ a * q₂ ^ a).divisors ↔ ∃ i ≤ a, ∃ j ≤ a, x = q₁ ^ i * q₂ ^ j := by
  have hm0 : q₁ ^ a * q₂ ^ a ≠ 0 :=
    mul_ne_zero (pow_ne_zero a hq₁.ne_zero) (pow_ne_zero a hq₂.ne_zero)
  rw [Nat.mem_divisors]
  refine ⟨fun ⟨hdvd, _⟩ => ?_, ?_⟩
  · have hx0 : x ≠ 0 := fun h => hm0 (by rwa [h, zero_dvd_iff] at hdvd)
    set i := x.factorization q₁
    set y := x / q₁ ^ i
    have hq1_ndvd : ¬ q₁ ∣ y := Nat.not_dvd_ordCompl hq₁ hx0
    have hxy : x = q₁ ^ i * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x q₁)).symm
    rw [hxy] at hdvd
    have hcop_i : Nat.Coprime (q₁ ^ i) (q₂ ^ a) :=
      (((Nat.coprime_primes hq₁ hq₂).mpr hne).pow_left i).pow_right a
    have hcop_y : Nat.Coprime y (q₁ ^ a) :=
      (hq₁.coprime_iff_not_dvd.mpr hq1_ndvd).symm.pow_right a
    have hi_d : q₁ ^ i ∣ q₁ ^ a :=
      hcop_i.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ y) hdvd)
    have hi_le : i ≤ a := (Nat.pow_dvd_pow_iff_le_right hq₁.one_lt).mp hi_d
    have hy_d : y ∣ q₂ ^ a := hcop_y.dvd_of_dvd_mul_left
      (dvd_trans (dvd_mul_left y (q₁ ^ i)) hdvd)
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq₂).mp hy_d
    exact ⟨i, hi_le, j, hj_le, by rw [hxy, hj_eq]⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow q₁ hi) (Nat.pow_dvd_pow q₂ hj), hm0⟩

private lemma pair_divisors_card {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) :
    (q₁ ^ a * q₂ ^ a).divisors.card = (a + 1) ^ 2 := by
  have hcop : Nat.Coprime (q₁ ^ a) (q₂ ^ a) :=
    (((Nat.coprime_primes hq₁ hq₂).mpr hne).pow_left a).pow_right a
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hq₁, Nat.divisors_prime_pow hq₂,
    Finset.card_map, Finset.card_map, Finset.card_range, sq]

private lemma blocks_pair_eq_one {M q₁ q₂ a : ℕ} (hM : 1 ≤ M) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) (h1 : q₁ ≤ M) (h2 : q₂ ≤ M * q₁ ^ a) :
    finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors = 1 := by
  have hcop : Nat.Coprime (q₁ ^ a) q₂ := ((Nat.coprime_primes hq₁ hq₂).mpr hne).pow_left a
  have hq1_blk : finsetBlocks M (q₁ ^ a).divisors = 1 := by
    rw [finsetBlocks_prime_pow M hq₁, if_pos h1]
  exact finsetBlocks_mul_pow_eq_one hM hq₂ (Nat.pow_pos hq₁.pos) hcop hq1_blk h2

/-- Classification of odd positive integers with `p^2` divisors (`p` prime): either `q^(p^2 - 1)`
for an odd prime `q`, or `q₁^(p - 1) * q₂^(p - 1)` for odd primes `3 ≤ q₁ < q₂`. -/
private lemma odd_divisors_card_eq_prime_sq {m p : ℕ} (hm : Odd m) (hp : p.Prime)
    (hc : m.divisors.card = p ^ 2) :
    (∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ m = q ^ (p ^ 2 - 1)) ∨
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ 3 ≤ q₁ ∧ q₁ < q₂ ∧
      m = q₁ ^ (p - 1) * q₂ ^ (p - 1)) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  have hprod : ∏ q ∈ m.primeFactors, (m.factorization q + 1) = p ^ 2 := by
    rw [← Nat.card_divisors hm0, hc]
  have hgt1 : ∀ q ∈ m.primeFactors, 2 ≤ m.factorization q + 1 := by
    intro q hq
    have := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    omega
  have hprime_ge3 : ∀ q ∈ m.primeFactors, q.Prime ∧ 3 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => by
      subst h
      exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hqd)
    have := hqp.two_le
    exact ⟨hqp, by omega⟩
  have hdvd_p2 : ∀ q ∈ m.primeFactors,
      m.factorization q + 1 = p ∨ m.factorization q + 1 = p ^ 2 := by
    intro q hq
    have hd : m.factorization q + 1 ∣ p ^ 2 :=
      hprod ▸ Finset.dvd_prod_of_mem (fun r => m.factorization r + 1) hq
    obtain ⟨k, hk2, heq⟩ := (Nat.dvd_prime_pow hp).mp hd
    have h2 := hgt1 q hq
    interval_cases k
    · simp only [pow_zero] at heq; omega
    · exact Or.inl (by simpa using heq)
    · exact Or.inr heq
  have hcard_le2 : m.primeFactors.card ≤ 2 := by
    by_contra hgt
    obtain ⟨S, hSm, hSc⟩ := Finset.exists_subset_card_eq (show 3 ≤ m.primeFactors.card by omega)
    have hp_le : ∏ q ∈ S, p ≤ ∏ q ∈ S, (m.factorization q + 1) :=
      nat_prod_le_prod (fun q hq => by
        rcases hdvd_p2 q (hSm hq) with h | h
        · omega
        · rw [h, sq]; exact Nat.le_mul_of_pos_left p hp.pos)
    have hsub : ∏ q ∈ S, (m.factorization q + 1) ≤
        ∏ q ∈ m.primeFactors, (m.factorization q + 1) :=
      nat_prod_le_prod_of_subset hSm (fun q hq => by have := hgt1 q hq; omega)
    rw [Finset.prod_const, hSc] at hp_le
    rw [hprod] at hsub
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  rcases m.primeFactors.card.eq_zero_or_pos with hc0 | hcpos
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod
    have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    omega
  · have h12 : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
    change (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m at hfac
    rcases h12 with hc1 | hc2
    · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc1
      have hqm : q ∈ m.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
      obtain ⟨hqp, hq3⟩ := hprime_ge3 q hqm
      rw [hq_eq, Finset.prod_singleton] at hprod hfac
      exact Or.inl ⟨q, hqp, hq3, by rw [← hfac, show m.factorization q = p ^ 2 - 1 by omega]⟩
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
      have ham : a ∈ m.primeFactors := by rw [hab_eq]; simp
      have hbm : b ∈ m.primeFactors := by rw [hab_eq]; simp
      obtain ⟨hap, ha3⟩ := hprime_ge3 a ham
      obtain ⟨hbp, hb3⟩ := hprime_ge3 b hbm
      rw [hab_eq, Finset.prod_pair hab] at hprod hfac
      have ha_eq : m.factorization a = p - 1 := by
        rcases hdvd_p2 a ham with ha1 | ha2
        · omega
        · have hb2 := hgt1 b hbm
          rw [ha2] at hprod
          nlinarith [Nat.pow_pos hp.pos (n := 2)]
      have hb_eq : m.factorization b = p - 1 := by
        have ha1 : m.factorization a + 1 = p := by have := hp.two_le; omega
        rw [ha1, sq] at hprod
        have : m.factorization b + 1 = p := mul_left_cancel₀ hp.ne_zero hprod
        omega
      have hm_eq : m = a ^ (p - 1) * b ^ (p - 1) := by rw [← hfac, ha_eq, hb_eq]
      right
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hap, hbp, ha3, hlt, hm_eq⟩
      · exact ⟨b, a, hbp, hap, hb3, hgt, by rw [hm_eq, mul_comm]⟩

/-- Two-vector lattice-step corner-trapping upper bound on `finsetBlocks M (q₁^a * q₂^a).divisors`:
if `q₁^u₁ < q₂^v₁ ≤ M * q₁^u₁` and `q₂^v₂ < q₁^u₂ ≤ M * q₂^v₂`, every gap exponent `(i, j)` lies in
`[0, u₁ - 1] × [0, v₂ - 1]` or `[a + 1 - u₂, a] × [a + 1 - v₁, a]`, giving at most `2 * G + 1`
blocks by palindromic parity when `u₁ * v₂ + u₂ * v₁ ≤ 2 * G + 1`. -/
private lemma blocks_pair_ub {M q₁ q₂ a u₁ v₁ u₂ v₂ G : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hu₁ : 1 ≤ u₁) (hv₁ : 1 ≤ v₁) (hu₂ : 1 ≤ u₂) (hv₂ : 1 ≤ v₂)
    (ha1 : u₁ + u₂ - 1 ≤ a) (ha2 : v₁ + v₂ - 1 ≤ a) (hodd : Odd (a + 1))
    (h1 : q₁ ^ u₁ < q₂ ^ v₁) (h1M : q₂ ^ v₁ ≤ M * q₁ ^ u₁)
    (h2 : q₂ ^ v₂ < q₁ ^ u₂) (h2M : q₁ ^ u₂ ≤ M * q₂ ^ v₂)
    (hG : u₁ * v₂ + u₂ * v₁ ≤ 2 * G + 1) :
    finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors ≤ 2 * G + 1 := by
  set m := q₁ ^ a * q₂ ^ a
  have hm_pos : 0 < m := Nat.mul_pos (Nat.pow_pos hq₁.pos) (Nat.pow_pos hq₂.pos)
  have hne_d : m.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
  rw [finsetBlocks_eq_one_add_card_gapSet M hne_d]
  have hodd_d : Odd m.divisors.card := by
    rw [pair_divisors_card hq₁ hq₂ hne]; exact hodd.pow
  have hev : Even (gapSet M m.divisors).card := even_card_gapSet_of_odd_divisors M hm_pos hodd_d
  set B₁ : Finset (ℕ × ℕ) := Finset.range u₁ ×ˢ Finset.range v₂
  set B₂ : Finset (ℕ × ℕ) :=
    Finset.Ico (a + 1 - u₂) (a + 1) ×ˢ Finset.Ico (a + 1 - v₁) (a + 1)
  set f : ℕ × ℕ → ℕ := fun x => q₁ ^ x.1 * q₂ ^ x.2
  have hsub : gapSet M m.divisors ⊆ (B₁ ∪ B₂).image f := by
    intro x hx
    obtain ⟨hxd, _, hgap⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hia, j, hja, rfl⟩ := (pair_mem_divisors_iff hq₁ hq₂ hne).mp hxd
    have hnot1 : ¬ (u₁ ≤ i ∧ j + v₁ ≤ a) := by
      rintro ⟨hi, hj⟩
      set y := q₁ ^ (i - u₁) * q₂ ^ (j + v₁)
      have hyd : y ∈ m.divisors :=
        (pair_mem_divisors_iff hq₁ hq₂ hne).mpr ⟨i - u₁, by omega, j + v₁, hj, rfl⟩
      have hpos_c : 0 < q₁ ^ (i - u₁) * q₂ ^ j :=
        Nat.mul_pos (Nat.pow_pos hq₁.pos) (Nat.pow_pos hq₂.pos)
      have hx_eq : q₁ ^ i * q₂ ^ j = q₁ ^ u₁ * (q₁ ^ (i - u₁) * q₂ ^ j) := by
        rw [← mul_assoc, ← pow_add, show u₁ + (i - u₁) = i by omega]
      have hy_eq : y = q₂ ^ v₁ * (q₁ ^ (i - u₁) * q₂ ^ j) := by
        dsimp only [y]; rw [pow_add]; ring
      have hlt : q₁ ^ i * q₂ ^ j < y := by
        rw [hx_eq, hy_eq]; exact Nat.mul_lt_mul_of_pos_right h1 hpos_c
      have hle : y ≤ M * (q₁ ^ i * q₂ ^ j) := by
        rw [hx_eq, hy_eq, ← mul_assoc (M : ℕ)]; exact Nat.mul_le_mul_right _ h1M
      exact absurd (hgap y hyd hlt) (by omega)
    have hnot2 : ¬ (i + u₂ ≤ a ∧ v₂ ≤ j) := by
      rintro ⟨hi, hj⟩
      set y := q₁ ^ (i + u₂) * q₂ ^ (j - v₂)
      have hyd : y ∈ m.divisors :=
        (pair_mem_divisors_iff hq₁ hq₂ hne).mpr ⟨i + u₂, hi, j - v₂, by omega, rfl⟩
      have hpos_c : 0 < q₁ ^ i * q₂ ^ (j - v₂) :=
        Nat.mul_pos (Nat.pow_pos hq₁.pos) (Nat.pow_pos hq₂.pos)
      have hx_eq : q₁ ^ i * q₂ ^ j = q₂ ^ v₂ * (q₁ ^ i * q₂ ^ (j - v₂)) := by
        rw [show q₂ ^ j = q₂ ^ v₂ * q₂ ^ (j - v₂) by
          rw [← pow_add, show v₂ + (j - v₂) = j by omega]]; ring
      have hy_eq : y = q₁ ^ u₂ * (q₁ ^ i * q₂ ^ (j - v₂)) := by
        dsimp only [y]; rw [pow_add]; ring
      have hlt : q₁ ^ i * q₂ ^ j < y := by
        rw [hx_eq, hy_eq]; exact Nat.mul_lt_mul_of_pos_right h2 hpos_c
      have hle : y ≤ M * (q₁ ^ i * q₂ ^ j) := by
        rw [hx_eq, hy_eq, ← mul_assoc (M : ℕ)]; exact Nat.mul_le_mul_right _ h2M
      exact absurd (hgap y hyd hlt) (by omega)
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_union.mpr ?_, rfl⟩
    by_cases hi1 : i < u₁
    · left
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hi1, Finset.mem_range.mpr (by omega)⟩
    · right
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcard : (gapSet M m.divisors).card ≤ u₁ * v₂ + u₂ * v₁ := calc
    (gapSet M m.divisors).card ≤ ((B₁ ∪ B₂).image f).card := Finset.card_le_card hsub
    _ ≤ (B₁ ∪ B₂).card := Finset.card_image_le
    _ ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    _ = u₁ * v₂ + u₂ * v₁ := by
      simp only [B₁, B₂, Finset.card_product, Finset.card_range, Nat.card_Ico]
      rw [show a + 1 - (a + 1 - u₂) = u₂ by omega,
        show a + 1 - (a + 1 - v₁) = v₁ by omega]
  rcases hev with ⟨c, hc⟩
  omega

/-- Rational-weight lattice-gap lower bound on `finsetBlocks M (p₁^a * p₂^a).divisors`: when
`p₁^s < p₂^r` (`gcd(r, s) = 1`) and `M * p₂^d < p₁^⌈(s * d + 1) / r⌉` for the top `r` indices
`d ≤ V`, every lattice point `(i, j) ∈ [0, s - 1] × [0, V]` with `r * i + s * j ≤ K` is an
`M`-gap whose complement dual `gapDual` is disjoint from the family, yielding at least `2 * G + 1`
blocks. -/
private lemma blocks_pair_lb_gap {M p₁ p₂ r s V c₀ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hr : 1 ≤ r)
    (hc₀V : c₀ ≤ V) (hc₀_dvd : r ∣ s * c₀ + 1) (hside : p₁ ^ s < p₂ ^ r)
    (hd_top : ∀ i < min r (V + 1), M * p₂ ^ (V - i) < p₁ ^ ((s * (V - i) + r) / r))
    {i₀ j₀ i₁ j₁ : ℕ} (hjV : j₀ ≤ V + j₁) (hw : r * i₀ + s * j₀ < r * i₁ + s * j₁) :
    M * (p₁ ^ i₀ * p₂ ^ j₀) < p₁ ^ i₁ * p₂ ^ j₁ := by
  have hd_all : ∀ d ≤ V, M * p₂ ^ d < p₁ ^ ((s * d + r) / r) := by
    suffices hstep : ∀ k ≤ V, M * p₂ ^ (V - k) < p₁ ^ ((s * (V - k) + r) / r) by
      intro d hd
      have h := hstep (V - d) (by omega)
      rwa [show V - (V - d) = d by omega] at h
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hkr : k < r
      · exact hd_top k (by omega)
      · have hprev := ih (k - r) (by omega) (by omega)
        set d := V - k
        rw [show V - (k - r) = d + r by omega] at hprev
        have hdiv_eq : (s * (d + r) + r) / r = (s * d + r) / r + s := by
          rw [show s * (d + r) + r = (s * d + r) + r * s by ring]
          exact Nat.add_mul_div_left _ _ hr
        rw [hdiv_eq, pow_add, pow_add, ← mul_assoc] at hprev
        have hle_rhs : p₁ ^ ((s * d + r) / r) * p₁ ^ s ≤ p₁ ^ ((s * d + r) / r) * p₂ ^ r :=
          Nat.mul_le_mul_left _ hside.le
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hprev hle_rhs) (Nat.zero_le _)
  have hMr : M ^ r < p₁ := by
    obtain ⟨u₀, hu₀⟩ := hc₀_dvd
    have hdiv0 : (s * c₀ + r) / r = u₀ := by
      have : s * c₀ + r = (r - 1) + r * u₀ := by omega
      rw [this, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
    have h0 := hd_all c₀ hc₀V
    rw [hdiv0] at h0
    have hpow : (M * p₂ ^ c₀) ^ r < (p₁ ^ u₀) ^ r := Nat.pow_lt_pow_left h0 (by omega)
    rw [mul_pow, ← pow_mul p₂ c₀ r, ← pow_mul p₁ u₀ r, mul_comm u₀ r, ← hu₀, pow_succ',
      mul_comm c₀ r] at hpow
    have hle_p : p₁ * p₁ ^ (s * c₀) ≤ p₁ * p₂ ^ (r * c₀) := by
      rw [pow_mul p₁ s c₀, pow_mul p₂ r c₀]
      exact Nat.mul_le_mul_left p₁ (Nat.pow_le_pow_left hside.le c₀)
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hpow hle_p) (Nat.zero_le _)
  have hgap : ∀ i₀ j₀ i₁ j₁ : ℕ, j₀ ≤ V + j₁ → r * i₀ + s * j₀ < r * i₁ + s * j₁ →
      M * (p₁ ^ i₀ * p₂ ^ j₀) < p₁ ^ i₁ * p₂ ^ j₁ := by
    intro i₀ j₀ i₁ j₁ hjV hw
    by_cases hjj : j₁ ≤ j₀
    · set d := j₀ - j₁
      have hdV : d ≤ V := by omega
      have hi_le : i₀ ≤ i₁ := by nlinarith
      have hri : s * d + 1 ≤ r * (i₁ - i₀) := by
        have : s * d = s * j₀ - s * j₁ := Nat.mul_sub_left_distrib s j₀ j₁
        have : r * (i₁ - i₀) = r * i₁ - r * i₀ := Nat.mul_sub_left_distrib r i₁ i₀
        have : s * j₁ ≤ s * j₀ := Nat.mul_le_mul_left s hjj
        omega
      have hdiv_le : (s * d + r) / r ≤ i₁ - i₀ := by
        rw [Nat.div_le_iff_le_mul_add_pred hr]; omega
      have hstep : M * p₂ ^ d < p₁ ^ (i₁ - i₀) :=
        lt_of_lt_of_le (hd_all d hdV) (Nat.pow_le_pow_right hp₁.pos hdiv_le)
      have hc_pos : 0 < p₁ ^ i₀ * p₂ ^ j₁ :=
        Nat.mul_pos (Nat.pow_pos hp₁.pos) (Nat.pow_pos hp₂.pos)
      calc
        M * (p₁ ^ i₀ * p₂ ^ j₀) = M * p₂ ^ d * (p₁ ^ i₀ * p₂ ^ j₁) := by
          rw [show p₂ ^ j₀ = p₂ ^ d * p₂ ^ j₁ by
            rw [← pow_add, show d + j₁ = j₀ by omega]]; ring
        _ < p₁ ^ (i₁ - i₀) * (p₁ ^ i₀ * p₂ ^ j₁) := Nat.mul_lt_mul_of_pos_right hstep hc_pos
        _ = p₁ ^ i₁ * p₂ ^ j₁ := by
          rw [← mul_assoc, ← pow_add, show i₁ - i₀ + i₀ = i₁ by omega]
    · set δ := j₁ - j₀
      have hri : r * i₀ + 1 ≤ r * i₁ + s * δ := by
        have : s * δ = s * j₁ - s * j₀ := Nat.mul_sub_left_distrib s j₁ j₀
        have : s * j₀ ≤ s * j₁ := Nat.mul_le_mul_left s (by omega)
        omega
      by_contra hge
      have hpow_le : (p₁ ^ i₁ * p₂ ^ j₁) ^ r ≤ (M * (p₁ ^ i₀ * p₂ ^ j₀)) ^ r :=
        Nat.pow_le_pow_left (by omega) r
      have hpos_c : 0 < p₁ ^ (r * i₀) * p₂ ^ (r * j₀) :=
        Nat.mul_pos (Nat.pow_pos hp₁.pos) (Nat.pow_pos hp₂.pos)
      have hpow_lt : (M * (p₁ ^ i₀ * p₂ ^ j₀)) ^ r < (p₁ ^ i₁ * p₂ ^ j₁) ^ r := calc
        (M * (p₁ ^ i₀ * p₂ ^ j₀)) ^ r = M ^ r * (p₁ ^ (r * i₀) * p₂ ^ (r * j₀)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i₀ r, mul_comm j₀ r]
        _ < p₁ * (p₁ ^ (r * i₀) * p₂ ^ (r * j₀)) := Nat.mul_lt_mul_of_pos_right hMr hpos_c
        _ = p₁ ^ (r * i₀ + 1) * p₂ ^ (r * j₀) := by rw [← mul_assoc, pow_succ']
        _ ≤ p₁ ^ (r * i₁ + s * δ) * p₂ ^ (r * j₀) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp₁.pos hri)
        _ = p₁ ^ (r * i₁) * (p₁ ^ s) ^ δ * p₂ ^ (r * j₀) := by rw [pow_add, pow_mul p₁ s δ]
        _ ≤ p₁ ^ (r * i₁) * (p₂ ^ r) ^ δ * p₂ ^ (r * j₀) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside.le δ))
        _ = (p₁ ^ i₁ * p₂ ^ j₁) ^ r := by
          rw [mul_assoc, ← pow_mul, ← pow_add,
            show r * δ + r * j₀ = r * j₁ by
              rw [← mul_add, show δ + j₀ = j₁ by omega],
            mul_pow, ← pow_mul, ← pow_mul, mul_comm i₁ r, mul_comm j₁ r]
      omega
  exact hgap i₀ j₀ i₁ j₁ hjV hw

private lemma blocks_pair_lb {M p₁ p₂ a r s V K c₀ G : ℕ}
    (hM : 1 ≤ M) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hcop : Nat.Coprime r s)
    (hc₀V : c₀ ≤ V) (hc₀_dvd : r ∣ s * c₀ + 1)
    (hside : p₁ ^ s < p₂ ^ r)
    (hd_top : ∀ i < min r (V + 1), M * p₂ ^ (V - i) < p₁ ^ ((s * (V - i) + r) / r))
    (hdom : r * (s - 1) < s * (V + 1) ∨ K < s * (V + 1))
    (ha : (min (s - 1) (K / r) + 1 ≤ a ∧ V ≤ a ∧ 2 * K + r < (r + s) * a) ∨
      (min (s - 1) (K / r) ≤ a ∧ V + 1 ≤ a ∧ 2 * K + s < (r + s) * a))
    (hG : G ≤ ∑ i ∈ Finset.range s, if r * i ≤ K then min V ((K - r * i) / s) + 1 else 0) :
    2 * G + 1 ≤ finsetBlocks M (p₁ ^ a * p₂ ^ a).divisors := by
  have hgap : ∀ i₀ j₀ i₁ j₁ : ℕ, j₀ ≤ V + j₁ → r * i₀ + s * j₀ < r * i₁ + s * j₁ →
      M * (p₁ ^ i₀ * p₂ ^ j₀) < p₁ ^ i₁ * p₂ ^ j₁ := fun i₀ j₀ i₁ j₁ hjV hw =>
    blocks_pair_lb_gap hp₁ hp₂ hr hc₀V hc₀_dvd hside hd_top hjV hw
  set m := p₁ ^ a * p₂ ^ a
  have hm_pos : 0 < m := Nat.mul_pos (Nat.pow_pos hp₁.pos) (Nat.pow_pos hp₂.pos)
  have hne_d : m.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
  rw [finsetBlocks_eq_one_add_card_gapSet M hne_d]
  set L : Finset (ℕ × ℕ) :=
    (Finset.range s ×ˢ Finset.range (V + 1)).filter (fun x => r * x.1 + s * x.2 ≤ K)
  have hL_card : G ≤ L.card := by
    refine le_trans hG (le_of_eq ?_)
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hri : r * i ≤ K
    · rw [if_pos hri, ← Finset.card_filter]
      set b := min V ((K - r * i) / s)
      have hfilt : (Finset.range (V + 1)).filter (fun j => r * i + s * j ≤ K) =
          Finset.range (b + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, b]
        refine ⟨fun ⟨hjV, hjK⟩ => ?_, fun hjb => ?_⟩
        · have hjs : j ≤ (K - r * i) / s :=
            (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; omega)
          omega
        · have hjs : j ≤ (K - r * i) / s := by omega
          have hmul : s * j ≤ K - r * i := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hs).mp hjs
          exact ⟨by omega, by omega⟩
      rw [hfilt, Finset.card_range]
    · rw [if_neg hri]
      refine (Finset.sum_eq_zero (fun j _ => if_neg ?_)).symm
      exact fun hc => hri (le_trans (Nat.le_add_right _ _) hc)
  set f : ℕ × ℕ → ℕ := fun x => p₁ ^ x.1 * p₂ ^ x.2
  have hf_inj : Function.Injective f := pair_pow_inj hp₁ hp₂ hne
  have hL_bounds : ∀ x ∈ L, x.1 < s ∧ x.1 ≤ min (s - 1) (K / r) ∧ x.2 ≤ V ∧
      r * x.1 + s * x.2 ≤ K ∧ x.1 ≤ a ∧ x.2 ≤ a := by
    intro x hx
    obtain ⟨hprod, hK⟩ := Finset.mem_filter.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hprod
    have his : x.1 < s := Finset.mem_range.mp hi
    have hjV : x.2 ≤ V := by have := Finset.mem_range.mp hj; omega
    have hiK : x.1 ≤ K / r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)
    have hmin : x.1 ≤ min (s - 1) (K / r) := by omega
    exact ⟨his, hmin, hjV, hK, by omega, by omega⟩
  have hord : ∀ x ∈ L, ∀ i₁ j₁ : ℕ, f x < p₁ ^ i₁ * p₂ ^ j₁ →
      r * x.1 + s * x.2 < r * i₁ + s * j₁ := by
    intro ⟨i₀, j₀⟩ hx i₁ j₁ hlt
    obtain ⟨hi₀s, _, _, hK₀, _, _⟩ := hL_bounds (i₀, j₀) hx
    dsimp only [f] at hlt ⊢
    by_contra hge
    set q := i₁ / s
    set i₁' := i₁ % s
    set j₁' := j₁ + r * q
    have hi₁_eq : s * q + i₁' = i₁ := Nat.div_add_mod i₁ s
    have hi₁'s : i₁' < s := Nat.mod_lt i₁ hs
    have hw_eq : r * i₁' + s * j₁' = r * i₁ + s * j₁ := by
      dsimp only [j₁']
      calc r * i₁' + s * (j₁ + r * q) = r * (s * q + i₁') + s * j₁ := by ring
        _ = r * i₁ + s * j₁ := by rw [hi₁_eq]
    have hval_le : p₁ ^ i₁ * p₂ ^ j₁ ≤ p₁ ^ i₁' * p₂ ^ j₁' := calc
      p₁ ^ i₁ * p₂ ^ j₁ = p₁ ^ i₁' * (p₁ ^ s) ^ q * p₂ ^ j₁ := by
        rw [← hi₁_eq, pow_add, pow_mul, mul_comm (p₁ ^ i₁')]
      _ ≤ p₁ ^ i₁' * (p₂ ^ r) ^ q * p₂ ^ j₁ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside.le q))
      _ = p₁ ^ i₁' * p₂ ^ j₁' := by
        dsimp only [j₁']; rw [mul_assoc, ← pow_mul, ← pow_add, add_comm j₁]
    have hlt' : p₁ ^ i₀ * p₂ ^ j₀ < p₁ ^ i₁' * p₂ ^ j₁' := lt_of_lt_of_le hlt hval_le
    have hw_le : r * i₁' + s * j₁' ≤ r * i₀ + s * j₀ := by omega
    have hj₁'V : j₁' ≤ V + j₀ := by
      rcases hdom with hd1 | hd2
      · have h1 : s * j₁' < s * (V + 1 + j₀) := by
          have : r * i₀ ≤ r * (s - 1) := Nat.mul_le_mul_left r (by omega)
          nlinarith
        have : j₁' < V + 1 + j₀ := lt_of_mul_lt_mul_left h1 (Nat.zero_le s)
        omega
      · have h1 : s * j₁' < s * (V + 1) := by nlinarith
        have : j₁' < V + 1 := lt_of_mul_lt_mul_left h1 (Nat.zero_le s)
        omega
    rcases eq_or_lt_of_le hw_le with heq_w | hlt_w
    · have hi_eq : i₁' = i₀ := by
        rcases le_or_gt i₁' i₀ with hle_i | hgt_i
        · have hdvd : s ∣ r * (i₀ - i₁') := ⟨j₁' - j₀, by
            have : r * (i₀ - i₁') = r * i₀ - r * i₁' := Nat.mul_sub_left_distrib r i₀ i₁'
            have : s * (j₁' - j₀) = s * j₁' - s * j₀ := Nat.mul_sub_left_distrib s j₁' j₀
            have : r * i₁' ≤ r * i₀ := Nat.mul_le_mul_left r hle_i
            omega⟩
          have hs_dvd : s ∣ i₀ - i₁' := hcop.symm.dvd_of_dvd_mul_left hdvd
          rcases eq_or_ne (i₀ - i₁') 0 with h0 | hn0
          · omega
          · have := Nat.le_of_dvd (by omega) hs_dvd; omega
        · have hdvd : s ∣ r * (i₁' - i₀) := ⟨j₀ - j₁', by
            have : r * (i₁' - i₀) = r * i₁' - r * i₀ := Nat.mul_sub_left_distrib r i₁' i₀
            have : s * (j₀ - j₁') = s * j₀ - s * j₁' := Nat.mul_sub_left_distrib s j₀ j₁'
            have : r * i₀ ≤ r * i₁' := Nat.mul_le_mul_left r hgt_i.le
            omega⟩
          have hs_dvd : s ∣ i₁' - i₀ := hcop.symm.dvd_of_dvd_mul_left hdvd
          have := Nat.le_of_dvd (by omega) hs_dvd; omega
      subst hi_eq
      have hmul_j : s * j₁' = s * j₀ := by omega
      have hj_eq : j₁' = j₀ := mul_left_cancel₀ (show s ≠ 0 by omega) hmul_j
      subst hj_eq
      exact lt_irrefl _ hlt'
    · have hbad := hgap i₁' j₁' i₀ j₀ hj₁'V hlt_w
      have h1le : p₁ ^ i₁' * p₂ ^ j₁' ≤ M * (p₁ ^ i₁' * p₂ ^ j₁') :=
        le_mul_of_one_le_left (Nat.zero_le _) hM
      omega
  set A : Finset ℕ := L.image f
  have hA_sub : A ⊆ gapSet M m.divisors := by
    intro d hd
    obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_, _, hjV, hKx, hia, hja⟩ := hL_bounds x hxL
    have hxd : f x ∈ m.divisors :=
      (pair_mem_divisors_iff hp₁ hp₂ hne).mpr ⟨x.1, hia, x.2, hja, rfl⟩
    have hlt_m : f x < m := by
      have hle_m : p₁ ^ x.1 * p₂ ^ x.2 ≤ p₁ ^ a * p₂ ^ a :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hp₁.pos hia) (Nat.pow_le_pow_right hp₂.pos hja)
      rcases eq_or_lt_of_le hle_m with heq_m | hlt_m
      · have hpair : x = (a, a) := hf_inj heq_m
        have h1 : x.1 = a := congrArg Prod.fst hpair
        have h2 : x.2 = a := congrArg Prod.snd hpair
        rw [h1, h2] at hKx
        have : (r + s) * a = r * a + s * a := add_mul r s a
        omega
      · exact hlt_m
    refine Finset.mem_filter.mpr ⟨hxd, ⟨m, Nat.mem_divisors_self m hm_pos.ne', hlt_m⟩, ?_⟩
    intro y hyd hxy
    obtain ⟨i₁, _, j₁, _, rfl⟩ := (pair_mem_divisors_iff hp₁ hp₂ hne).mp hyd
    exact hgap x.1 x.2 i₁ j₁ (by omega) (hord x hxL i₁ j₁ hxy)
  set B : Finset ℕ := A.image (gapDual m)
  have hB_sub : B ⊆ gapSet M m.divisors := by
    intro z hz
    obtain ⟨d, hdA, rfl⟩ := Finset.mem_image.mp hz
    exact (gapDual_spec hm_pos (hA_sub hdA)).1
  have hB_card : B.card = A.card := Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ heq => by
    have h1 := (gapDual_spec hm_pos (hA_sub hd₁)).2.2.1
    have h2 := (gapDual_spec hm_pos (hA_sub hd₂)).2.2.1
    rw [← h1, heq, h2])
  have hA_card : A.card = L.card := Finset.card_image_of_injective L hf_inj
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨x₂, hx₂L, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨d, hdA, hdual⟩ := Finset.mem_image.mp hzB
    obtain ⟨x₀, hx₀L, rfl⟩ := Finset.mem_image.mp hdA
    obtain ⟨_, hmin₀, hj₀V, hK₀, hi₀a, hj₀a⟩ := hL_bounds x₀ hx₀L
    obtain ⟨_, _, hj₂V, hK₂, hi₂a, hj₂a⟩ := hL_bounds x₂ hx₂L
    have hnext_eq : nextDiv m (f x₀) = p₁ ^ (a - x₂.1) * p₂ ^ (a - x₂.2) := by
      have hdiv := (gapDual_spec hm_pos (hA_sub hdA)).2.2.2
      rw [hdual] at hdiv
      rw [← hdiv]
      symm
      refine Nat.eq_div_of_mul_eq_right
        (Nat.mul_pos (Nat.pow_pos hp₁.pos) (Nat.pow_pos hp₂.pos)).ne' ?_
      dsimp only [f, m]
      calc p₁ ^ x₂.1 * p₂ ^ x₂.2 * (p₁ ^ (a - x₂.1) * p₂ ^ (a - x₂.2))
          = (p₁ ^ x₂.1 * p₁ ^ (a - x₂.1)) * (p₂ ^ x₂.2 * p₂ ^ (a - x₂.2)) := by ring
        _ = p₁ ^ a * p₂ ^ a := by
          rw [← pow_add, ← pow_add, show x₂.1 + (a - x₂.1) = a by omega,
            show x₂.2 + (a - x₂.2) = a by omega]
    obtain ⟨i', j', hi'a, hj'a, hlt_step, hw_step⟩ :
        ∃ i' j' : ℕ, i' ≤ a ∧ j' ≤ a ∧ f x₀ < p₁ ^ i' * p₂ ^ j' ∧
          r * x₂.1 + s * x₂.2 < r * (a - i') + s * (a - j') := by
      rcases ha with ⟨ha1, _, haK⟩ | ⟨_, ha2, haK⟩
      · refine ⟨x₀.1 + 1, x₀.2, by omega, hj₀a, ?_, ?_⟩
        · dsimp only [f]
          exact Nat.mul_lt_mul_of_pos_right
            (Nat.pow_lt_pow_right hp₁.one_lt (by omega)) (Nat.pow_pos hp₂.pos)
        · have : r * (a - (x₀.1 + 1)) = r * a - r * (x₀.1 + 1) :=
            Nat.mul_sub_left_distrib r a (x₀.1 + 1)
          have : s * (a - x₀.2) = s * a - s * x₀.2 := Nat.mul_sub_left_distrib s a x₀.2
          have : r * (x₀.1 + 1) ≤ r * a := Nat.mul_le_mul_left r (by omega)
          have : s * x₀.2 ≤ s * a := Nat.mul_le_mul_left s hj₀a
          have : r * (x₀.1 + 1) = r * x₀.1 + r := mul_add_one r x₀.1
          have : (r + s) * a = r * a + s * a := add_mul r s a
          omega
      · refine ⟨x₀.1, x₀.2 + 1, hi₀a, by omega, ?_, ?_⟩
        · dsimp only [f]
          exact Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_right hp₂.one_lt (by omega)) (Nat.pow_pos hp₁.pos)
        · have : r * (a - x₀.1) = r * a - r * x₀.1 := Nat.mul_sub_left_distrib r a x₀.1
          have : s * (a - (x₀.2 + 1)) = s * a - s * (x₀.2 + 1) :=
            Nat.mul_sub_left_distrib s a (x₀.2 + 1)
          have : r * x₀.1 ≤ r * a := Nat.mul_le_mul_left r hi₀a
          have : s * (x₀.2 + 1) ≤ s * a := Nat.mul_le_mul_left s (by omega)
          have : s * (x₀.2 + 1) = s * x₀.2 + s := mul_add_one s x₀.2
          have : (r + s) * a = r * a + s * a := add_mul r s a
          omega
    have hstep_d : p₁ ^ i' * p₂ ^ j' ∈ m.divisors :=
      (pair_mem_divisors_iff hp₁ hp₂ hne).mpr ⟨i', hi'a, j', hj'a, rfl⟩
    have hmin_le : p₁ ^ (a - x₂.1) * p₂ ^ (a - x₂.2) ≤ p₁ ^ i' * p₂ ^ j' := by
      rw [← hnext_eq]; exact (nextDiv_spec (hA_sub hdA)).2.2.2 _ hstep_d hlt_step
    have hflip : p₁ ^ (a - i') * p₂ ^ (a - j') ≤ p₁ ^ x₂.1 * p₂ ^ x₂.2 := by
      set C := (p₁ ^ x₂.1 * p₂ ^ x₂.2) * (p₁ ^ (a - i') * p₂ ^ (a - j'))
      have hmul1 := Nat.mul_le_mul_right C hmin_le
      have hlhs : (p₁ ^ (a - x₂.1) * p₂ ^ (a - x₂.2)) * C =
          m * (p₁ ^ (a - i') * p₂ ^ (a - j')) := by
        dsimp only [m, C]
        have h1 : p₁ ^ (a - x₂.1) * p₁ ^ x₂.1 = p₁ ^ a := by
          rw [← pow_add, show a - x₂.1 + x₂.1 = a by omega]
        have h2 : p₂ ^ (a - x₂.2) * p₂ ^ x₂.2 = p₂ ^ a := by
          rw [← pow_add, show a - x₂.2 + x₂.2 = a by omega]
        calc _ = (p₁ ^ (a - x₂.1) * p₁ ^ x₂.1) * (p₂ ^ (a - x₂.2) * p₂ ^ x₂.2) *
              (p₁ ^ (a - i') * p₂ ^ (a - j')) := by ring
          _ = _ := by rw [h1, h2]
      have hrhs : (p₁ ^ i' * p₂ ^ j') * C = m * (p₁ ^ x₂.1 * p₂ ^ x₂.2) := by
        dsimp only [m, C]
        have h1 : p₁ ^ i' * p₁ ^ (a - i') = p₁ ^ a := by
          rw [← pow_add, show i' + (a - i') = a by omega]
        have h2 : p₂ ^ j' * p₂ ^ (a - j') = p₂ ^ a := by
          rw [← pow_add, show j' + (a - j') = a by omega]
        calc _ = (p₁ ^ i' * p₁ ^ (a - i')) * (p₂ ^ j' * p₂ ^ (a - j')) *
              (p₁ ^ x₂.1 * p₂ ^ x₂.2) := by ring
          _ = _ := by rw [h1, h2]
      rw [hlhs, hrhs] at hmul1
      exact le_of_mul_le_mul_left hmul1 hm_pos
    have hbad := hgap x₂.1 x₂.2 (a - i') (a - j') (by omega) hw_step
    have h1le : p₁ ^ x₂.1 * p₂ ^ x₂.2 ≤ M * (p₁ ^ x₂.1 * p₂ ^ x₂.2) :=
      le_mul_of_one_le_left (Nat.zero_le _) hM
    omega
  have hcard_ge : 2 * L.card ≤ (gapSet M m.divisors).card := calc
    2 * L.card = A.card + B.card := by rw [hB_card, hA_card, two_mul]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (gapSet M m.divisors).card := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  omega

private lemma ub_int {M q₁ q₂ lo hi a₀ a G : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlo : lo ≤ q₂) (hhi : q₂ ≤ hi) (ha₀ : a₀ ≤ a) (hodd : Odd (a + 1))
    (u₁ v₁ u₂ v₂ : ℕ)
    (hc : q₁ < lo ∧ 1 ≤ u₁ ∧ 1 ≤ v₁ ∧ 1 ≤ u₂ ∧ 1 ≤ v₂ ∧
      u₁ + u₂ - 1 ≤ a₀ ∧ v₁ + v₂ - 1 ≤ a₀ ∧ u₁ * v₂ + u₂ * v₁ ≤ 2 * G + 1 ∧
      q₁ ^ u₁ < lo ^ v₁ ∧ hi ^ v₁ ≤ M * q₁ ^ u₁ ∧
      hi ^ v₂ < q₁ ^ u₂ ∧ q₁ ^ u₂ ≤ M * lo ^ v₂) :
    finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors ≤ 2 * G + 1 := by
  obtain ⟨hlt, hu₁, hv₁, hu₂, hv₂, ha1, ha2, hG, h1, h1M, h2, h2M⟩ := hc
  exact blocks_pair_ub hq₁ hq₂ (by omega) hu₁ hv₁ hu₂ hv₂ (by omega) (by omega) hodd
    (lt_of_lt_of_le h1 (Nat.pow_le_pow_left hlo v₁))
    (le_trans (Nat.pow_le_pow_left hhi v₁) h1M)
    (lt_of_le_of_lt (Nat.pow_le_pow_left hhi v₂) h2)
    (le_trans h2M (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hlo v₂))) hG

private lemma lb_int0 {M q₁ q₂ lo hi a₀ a G : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlo : lo ≤ q₂) (hhi : q₂ ≤ hi) (ha₀ : a₀ ≤ a) (r s V K c₀ : ℕ)
    (hc : 1 ≤ M ∧ q₁ < lo ∧ 1 ≤ r ∧ 1 ≤ s ∧ Nat.Coprime r s ∧ c₀ ≤ V ∧ r ∣ s * c₀ + 1 ∧
      q₁ ^ s < lo ^ r ∧ (r * (s - 1) < s * (V + 1) ∨ K < s * (V + 1)) ∧
      ((min (s - 1) (K / r) + 1 ≤ a₀ ∧ V ≤ a₀ ∧ 2 * K + r < (r + s) * a₀) ∨
        (min (s - 1) (K / r) ≤ a₀ ∧ V + 1 ≤ a₀ ∧ 2 * K + s < (r + s) * a₀)) ∧
      G ≤ ∑ i ∈ Finset.range s, if r * i ≤ K then min V ((K - r * i) / s) + 1 else 0)
    (hd : ∀ i < min r (V + 1), M * hi ^ (V - i) < q₁ ^ ((s * (V - i) + r) / r)) :
    2 * G + 1 ≤ finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors := by
  obtain ⟨hM, hlt, hr, hs, hcop, hc₀V, hc₀d, hside, hdom, ha, hG⟩ := hc
  have ha' : (min (s - 1) (K / r) + 1 ≤ a ∧ V ≤ a ∧ 2 * K + r < (r + s) * a) ∨
      (min (s - 1) (K / r) ≤ a ∧ V + 1 ≤ a ∧ 2 * K + s < (r + s) * a) := by
    have hmul : (r + s) * a₀ ≤ (r + s) * a := Nat.mul_le_mul_left _ ha₀
    rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  exact blocks_pair_lb hM hq₁ hq₂ (by omega) hr hs hcop hc₀V hc₀d
    (lt_of_lt_of_le hside (Nat.pow_le_pow_left hlo r))
    (fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hhi _)) (hd i hi))
    hdom ha' hG

private lemma lb_int1 {M q₁ q₂ lo hi a₀ a G : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlo : lo ≤ q₂) (hhi : q₂ ≤ hi) (ha₀ : a₀ ≤ a) (r s V K c₀ : ℕ)
    (hc : 1 ≤ M ∧ q₁ < lo ∧ 1 ≤ r ∧ 1 ≤ s ∧ Nat.Coprime r s ∧ c₀ ≤ V ∧ r ∣ s * c₀ + 1 ∧
      hi ^ s < q₁ ^ r ∧ (r * (s - 1) < s * (V + 1) ∨ K < s * (V + 1)) ∧
      ((min (s - 1) (K / r) + 1 ≤ a₀ ∧ V ≤ a₀ ∧ 2 * K + r < (r + s) * a₀) ∨
        (min (s - 1) (K / r) ≤ a₀ ∧ V + 1 ≤ a₀ ∧ 2 * K + s < (r + s) * a₀)) ∧
      G ≤ ∑ i ∈ Finset.range s, if r * i ≤ K then min V ((K - r * i) / s) + 1 else 0)
    (hd : ∀ i < min r (V + 1), M * q₁ ^ (V - i) < lo ^ ((s * (V - i) + r) / r)) :
    2 * G + 1 ≤ finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors := by
  obtain ⟨hM, hlt, hr, hs, hcop, hc₀V, hc₀d, hside, hdom, ha, hG⟩ := hc
  have ha' : (min (s - 1) (K / r) + 1 ≤ a ∧ V ≤ a ∧ 2 * K + r < (r + s) * a) ∨
      (min (s - 1) (K / r) ≤ a ∧ V + 1 ≤ a ∧ 2 * K + s < (r + s) * a) := by
    have hmul : (r + s) * a₀ ≤ (r + s) * a := Nat.mul_le_mul_left _ ha₀
    rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  rw [mul_comm (q₁ ^ a) (q₂ ^ a)]
  exact blocks_pair_lb hM hq₂ hq₁ (by omega) hr hs hcop hc₀V hc₀d
    (lt_of_le_of_lt (Nat.pow_le_pow_left hhi s) hside)
    (fun i hi => lt_of_lt_of_le (hd i hi) (Nat.pow_le_pow_left hlo _))
    hdom ha' hG

/-- Exact block formula in the regime `q₁^s < q₂ ≤ M * q₁^s`: if `M * q₂^t < q₁^(s * t + 1)` and
`q₁^(s * (t + 1) + 1) ≤ M * q₂^(t + 1)`, then `finsetBlocks M (q₁^a * q₂^a).divisors =
2 * (s * (t + 1)) + 1` for all `a ≥ s * (t + 2)` with `Odd (a + 1)`. -/
private lemma blocks_pair_exact_e1 {M q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hodd : Odd (a + 1)) (s t : ℕ) (ha : s * (t + 2) ≤ a)
    (hc : 1 ≤ M ∧ q₁ < q₂ ∧ 1 ≤ s ∧ q₁ ^ s < q₂ ∧ q₂ ≤ M * q₁ ^ s ∧
      M * q₂ ^ t < q₁ ^ (s * t + 1) ∧ q₁ ^ (s * (t + 1) + 1) ≤ M * q₂ ^ (t + 1)) :
    finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors = 2 * (s * (t + 1)) + 1 := by
  obtain ⟨hM, hlt, hs, h1, h1M, h2, h2M⟩ := hc
  have h2_lt : q₂ ^ (t + 1) < q₁ ^ (s * (t + 1) + 1) := by
    have hm1 : M * q₂ ^ (t + 1) < M * q₁ ^ (s * (t + 1) + 1) := calc
      M * q₂ ^ (t + 1) = (M * q₂ ^ t) * q₂ := by rw [pow_succ, mul_assoc]
      _ < q₁ ^ (s * t + 1) * (M * q₁ ^ s) :=
        Nat.mul_lt_mul_of_lt_of_le h2 h1M (Nat.mul_pos (by omega) (Nat.pow_pos hq₁.pos))
      _ = M * q₁ ^ (s * (t + 1) + 1) := by
        rw [show s * (t + 1) + 1 = (s * t + 1) + s by ring, pow_add]; ring
    exact lt_of_mul_lt_mul_left hm1 (Nat.zero_le M)
  have hst1_ge : s ≤ s * (t + 1) := Nat.le_mul_of_pos_right s (by omega)
  have hst2 : s * (t + 2) = s * (t + 1) + s := by ring
  have ht_le : t + 1 ≤ s * (t + 1) := Nat.le_mul_of_pos_left (t + 1) hs
  refine le_antisymm ?_ ?_
  · exact blocks_pair_ub hq₁ hq₂ hlt.ne hs le_rfl (by omega) (by omega)
      (by omega) (by omega) hodd (by rwa [pow_one]) (by rwa [pow_one]) h2_lt h2M
      (by rw [mul_one]; omega)
  · refine blocks_pair_lb hM hq₁ hq₂ hlt.ne le_rfl hs (Nat.coprime_one_left s)
      (Nat.zero_le t) (dvd_refl _) (by rwa [pow_one]) ?_
      (Or.inr (show s * (t + 1) - 1 < s * (t + 1) by omega))
      (Or.inr ⟨by omega, by omega, ?_⟩) ?_
    · intro i hi
      rw [show i = 0 by omega]
      simpa using h2
    · have : (1 + s) * a = a + s * a := by ring
      have : a ≤ s * a := Nat.le_mul_of_pos_left a hs
      omega
    · have hsum : ∀ i ∈ Finset.range s,
          (if 1 * i ≤ s * (t + 1) - 1 then
            min t ((s * (t + 1) - 1 - 1 * i) / s) + 1 else 0) = t + 1 := by
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        rw [one_mul, if_pos (by omega)]
        have hdiv : (s * (t + 1) - 1 - i) / s = t := by
          have heq : s * (t + 1) - 1 - i = (s - 1 - i) + s * t := by
            have : s * (t + 1) = s * t + s := by ring
            omega
          rw [heq, Nat.add_mul_div_left _ _ hs,
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        rw [hdiv, min_self]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact block formula in the regime `q₁^(s - 1) ≤ q₂ < q₁^s ≤ M * q₂` (`s ≥ 2`): if
`M * q₁^(s * t) < q₁ * q₂^t` and `q₁ * q₂^(t + 1) ≤ M * q₁^(s * (t + 1))`, then
`finsetBlocks M (q₁^a * q₂^a).divisors = 2 * (s * (t + 1) - 1) + 1` for all `a ≥ s * (t + 2) - 2`
with `Odd (a + 1)`. -/
private lemma blocks_pair_exact_e2 {M q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hodd : Odd (a + 1)) (s t : ℕ) (ha : s * (t + 2) - 2 ≤ a)
    (hc : 1 ≤ M ∧ q₁ < q₂ ∧ 2 ≤ s ∧ q₁ ^ (s - 1) ≤ q₂ ∧ q₂ < q₁ ^ s ∧ q₁ ^ s ≤ M * q₂ ∧
      M * q₁ ^ (s * t) < q₁ * q₂ ^ t ∧ q₁ * q₂ ^ (t + 1) ≤ M * q₁ ^ (s * (t + 1))) :
    finsetBlocks M (q₁ ^ a * q₂ ^ a).divisors = 2 * (s * (t + 1) - 1) + 1 := by
  obtain ⟨hM, hlt, hs, hs1, h2, h2M, h1, h1M⟩ := hc
  have hst_add : s * (t + 1) = s * t + s := by ring
  have hst2_add : s * (t + 2) = s * t + 2 * s := by ring
  have hst1 : s ≤ s * (t + 1) := by omega
  have h2t : 2 * t ≤ s * t := Nat.mul_le_mul_right t hs
  have h1_lt : q₁ ^ (s * (t + 1) - 1) < q₂ ^ (t + 1) := by
    have hm1 : M * q₁ ^ (s * (t + 1) - 1) < M * q₂ ^ (t + 1) := by
      have hmul : q₁ * (M * q₁ ^ (s * (t + 1) - 1)) < q₁ * (M * q₂ ^ (t + 1)) := calc
        q₁ * (M * q₁ ^ (s * (t + 1) - 1))
            = M * (q₁ ^ 1 * q₁ ^ (s * (t + 1) - 1)) := by rw [pow_one]; ring
        _ = (M * q₁ ^ (s * t)) * q₁ ^ s := by
          rw [← pow_add, show 1 + (s * (t + 1) - 1) = s * t + s by omega, pow_add, mul_assoc]
        _ < (q₁ * q₂ ^ t) * (M * q₂) :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2M (Nat.mul_pos (by omega) hq₂.pos)
        _ = q₁ * (M * q₂ ^ (t + 1)) := by rw [pow_succ]; ring
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le q₁)
    exact lt_of_mul_lt_mul_left hm1 (Nat.zero_le M)
  have h1M' : q₂ ^ (t + 1) ≤ M * q₁ ^ (s * (t + 1) - 1) := by
    refine le_of_mul_le_mul_left ?_ hq₁.pos
    rwa [show q₁ * (M * q₁ ^ (s * (t + 1) - 1)) = M * q₁ ^ (s * (t + 1)) by
      calc q₁ * (M * q₁ ^ (s * (t + 1) - 1)) = M * (q₁ ^ (s * (t + 1) - 1) * q₁) := by ring
        _ = M * q₁ ^ (s * (t + 1)) := by
          rw [← pow_succ, show s * (t + 1) - 1 + 1 = s * (t + 1) by omega]]
  refine le_antisymm ?_ ?_
  · have h2s : 4 ≤ 2 * s := by omega
    have hmul_u : (s * (t + 1) - 1) * 1 + s * (t + 1) = 2 * (s * (t + 1) - 1) + 1 := by
      rw [mul_one]; omega
    exact blocks_pair_ub hq₁ hq₂ hlt.ne (by omega) (by omega) (by omega) le_rfl
      (by omega) (by omega) hodd h1_lt h1M' (by rwa [pow_one]) (by rwa [pow_one]) hmul_u.le
  · rw [mul_comm (q₁ ^ a) (q₂ ^ a)]
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht1_pos
    · simp only [zero_add, mul_one, mul_zero, pow_zero] at h1 ⊢
      have hMq1 : M < q₁ := by omega
      set m := q₂ ^ a * q₁ ^ a
      have hm_pos : 0 < m := Nat.mul_pos (Nat.pow_pos hq₂.pos) (Nat.pow_pos hq₁.pos)
      rw [finsetBlocks_eq_one_add_card_gapSet M ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩]
      set A : Finset ℕ := (Finset.range (s - 1)).image (fun j => q₁ ^ j)
      have hA_card : A.card = s - 1 := by
        rw [Finset.card_image_of_injective _ (Nat.pow_right_injective hq₁.one_lt),
          Finset.card_range]
      have hmk_d : ∀ j ≤ a, q₁ ^ j ∈ m.divisors := fun j hj =>
        (pair_mem_divisors_iff hq₂ hq₁ hlt.ne.symm).mpr ⟨0, by omega, j, hj, by simp⟩
      have hA_sub : A ⊆ gapSet M m.divisors := by
        intro d hd
        obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hd
        have hj : j < s - 1 := Finset.mem_range.mp hjr
        have hlt_n : q₁ ^ j < q₁ ^ (j + 1) := Nat.pow_lt_pow_right hq₁.one_lt (by omega)
        refine Finset.mem_filter.mpr
          ⟨hmk_d j (by omega), ⟨q₁ ^ (j + 1), hmk_d (j + 1) (by omega), hlt_n⟩, ?_⟩
        intro y hyd hxy
        obtain ⟨i₁, _, j₁, _, rfl⟩ := (pair_mem_divisors_iff hq₂ hq₁ hlt.ne.symm).mp hyd
        have hstep : M * q₁ ^ j < q₁ ^ (j + 1) := by
          rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hMq1 (Nat.pow_pos hq₁.pos)
        rcases eq_or_lt_of_le (Nat.zero_le i₁) with rfl | hi₁
        · simp only [pow_zero, one_mul] at hxy ⊢
          have hjj : j + 1 ≤ j₁ := by
            by_contra hle
            exact absurd (Nat.pow_le_pow_right hq₁.pos (show j₁ ≤ j by omega)) (by omega)
          exact lt_of_lt_of_le hstep (Nat.pow_le_pow_right hq₁.pos hjj)
        · have hge_q2 : q₂ ≤ q₂ ^ i₁ * q₁ ^ j₁ := le_trans
            (by simpa using Nat.pow_le_pow_right hq₂.pos hi₁)
            (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq₁.pos))
          exact lt_of_lt_of_le hstep
            (le_trans (Nat.pow_le_pow_right hq₁.pos (by omega)) (le_trans hs1 hge_q2))
      set B : Finset ℕ := A.image (gapDual m)
      have hB_sub : B ⊆ gapSet M m.divisors := fun z hz => by
        obtain ⟨d, hdA, rfl⟩ := Finset.mem_image.mp hz
        exact (gapDual_spec hm_pos (hA_sub hdA)).1
      have hB_card : B.card = A.card := Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ heq => by
        rw [← (gapDual_spec hm_pos (hA_sub hd₁)).2.2.1, heq,
          (gapDual_spec hm_pos (hA_sub hd₂)).2.2.1])
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨d, hdA, hdual⟩ := Finset.mem_image.mp hzB
        obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hdA
        have hj₀' : j₀ < s - 1 := Finset.mem_range.mp hj₀
        have hnd_spec := nextDiv_spec (hA_sub hdA)
        have hnd_le : nextDiv m (q₁ ^ j₀) ≤ q₁ ^ (j₀ + 1) :=
          hnd_spec.2.2.2 _ (hmk_d (j₀ + 1) (by omega))
            (Nat.pow_lt_pow_right hq₁.one_lt (by omega))
        have hmul_eq : q₁ ^ j₂ * nextDiv m (q₁ ^ j₀) = m := by
          rw [← hdual]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hnd_spec.1)
        have hq2_dvd : q₂ ∣ q₁ ^ j₂ * nextDiv m (q₁ ^ j₀) := by
          rw [hmul_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self q₂ (by omega)) _
        obtain ⟨i₁, _, j₁, _, heq⟩ := (pair_mem_divisors_iff hq₂ hq₁ hlt.ne.symm).mp hnd_spec.1
        rcases eq_or_lt_of_le (Nat.zero_le i₁) with rfl | hi₁
        · rw [heq, pow_zero, one_mul, ← pow_add] at hq2_dvd
          exact hlt.ne.symm ((hq₁.eq_one_or_self_of_dvd q₂
            (hq₂.dvd_of_dvd_pow hq2_dvd)).resolve_left hq₂.one_lt.ne')
        · have hge_q2 : q₂ ≤ nextDiv m (q₁ ^ j₀) := by
            rw [heq]
            exact le_trans (by simpa using Nat.pow_le_pow_right hq₂.pos hi₁)
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq₁.pos))
          have hle_q2 : q₁ ^ (j₀ + 1) ≤ q₂ :=
            le_trans (Nat.pow_le_pow_right hq₁.pos (by omega)) hs1
          have heq_q2 : q₁ ^ (j₀ + 1) = q₂ := by omega
          exact hlt.ne.symm ((hq₁.eq_one_or_self_of_dvd q₂
            (hq₂.dvd_of_dvd_pow ⟨1, by rw [mul_one, heq_q2]⟩)).resolve_left hq₂.one_lt.ne')
      have hcard_ge : 2 * (s - 1) ≤ (gapSet M m.divisors).card := calc
        2 * (s - 1) = A.card + B.card := by rw [hB_card, hA_card, two_mul]
        _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (gapSet M m.divisors).card := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
      omega
    set V := s * (t + 1) - 2
    have hV_le : V ≤ a := by omega
    have hs_le_st : s ≤ s * t := Nat.le_mul_of_pos_right s ht1_pos
    refine blocks_pair_lb (K := V) hM hq₂ hq₁ hlt.ne.symm (by omega) le_rfl
      (Nat.coprime_one_right s) (show s - 1 ≤ V by omega) ⟨1, by omega⟩ (by rwa [pow_one])
      ?_ (Or.inl (by simp)) (Or.inl ⟨by simp; omega, hV_le, ?_⟩) ?_
    · intro i hi
      by_cases hi_last : i = s - 1
      · have ht1 : 1 ≤ t := ht1_pos
        have hst_pos : 1 ≤ s * t := by nlinarith
        have hsub : V - i = s * t - 1 := by omega
        rw [hsub, one_mul, show s * t - 1 + s = (s - 1) + s * t by omega,
          Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le q₁)
        rwa [show q₁ * (M * q₁ ^ (s * t - 1)) = M * q₁ ^ (s * t) by
          calc q₁ * (M * q₁ ^ (s * t - 1)) = M * (q₁ ^ (s * t - 1) * q₁) := by ring
            _ = M * q₁ ^ (s * t) := by
              rw [← pow_succ, show s * t - 1 + 1 = s * t by omega]]
      · have hsub : V - i = s * t + (s - 2 - i) := by omega
        rw [hsub, one_mul,
          show s * t + (s - 2 - i) + s = (s - 2 - i) + s * (t + 1) by ring,
          Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add, pow_add, ← mul_assoc]
        calc M * q₁ ^ (s * t) * q₁ ^ (s - 2 - i)
            < q₁ * q₂ ^ t * q₁ ^ (s - 2 - i) := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hq₁.pos)
          _ = q₂ ^ t * q₁ ^ (s - 2 - i + 1) := by rw [pow_succ]; ring
          _ ≤ q₂ ^ t * q₁ ^ (s - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₁.pos (by omega))
          _ ≤ q₂ ^ t * q₂ := Nat.mul_le_mul_left _ hs1
          _ = q₂ ^ (t + 1) := (pow_succ q₂ t).symm
    · have : (s + 1) * a = s * a + a := add_one_mul s a
      have : 2 * a ≤ s * a := Nat.mul_le_mul_right a hs
      omega
    · simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_le, ↓reduceIte,
        tsub_zero, Nat.div_one, min_self]
      omega

/-- Boundary check at `a ≥ 18` for `q₁ = 3` and prime `281 ≤ q₂ ≤ 293`: for `a ≥ 20`,
`blocks_pair_ub` with `(5, 1, 16, 3)` yields at most `31` blocks; at `a = 18`, the truncation
`i₁ ≤ 18` adds `(3, 3)` and `(4, 3)` to `[0, 4] × [0, 2]`, producing at least `35` blocks. -/
private lemma blocks_three_281_293_ne33 {q₂ a : ℕ} (hq₂ : q₂.Prime)
    (hlo : 281 ≤ q₂) (hhi : q₂ ≤ 293) (ha₀ : 18 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 2 (3 ^ a * q₂ ^ a).divisors ≠ 33 := by
  have h3p : Nat.Prime 3 := by norm_num
  by_cases ha20 : 20 ≤ a
  · have hub := ub_int (M := 2) (G := 15) h3p hq₂ hlo hhi ha20 hodd 5 1 16 3 (by norm_num)
    omega
  · have ha18 : a = 18 := by rcases hodd with ⟨c, hc⟩; omega
    subst ha18
    suffices h35 : 35 ≤ finsetBlocks 2 (3 ^ 18 * q₂ ^ 18).divisors by omega
    have hne : (3 : ℕ) ≠ q₂ := by omega
    set m := 3 ^ 18 * q₂ ^ 18
    have hm_pos : 0 < m := by positivity
    rw [finsetBlocks_eq_one_add_card_gapSet 2 ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩]
    set S : Finset (ℕ × ℕ) := Finset.range 5 ×ˢ Finset.range 3 ∪ {(3, 3), (4, 3)}
    have hS_card : S.card = 17 := by
      rw [Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        omega
    set f : ℕ × ℕ → ℕ := fun x => 3 ^ x.1 * q₂ ^ x.2
    have hf_inj : Function.Injective f := pair_pow_inj h3p hq₂ hne
    have hq_lo : 3 ^ 5 < q₂ := by omega
    have hq_2 : 2 * q₂ ^ 2 < 3 ^ 11 := by nlinarith
    have hS_mem : ∀ x ∈ S, x.1 < 5 ∧ (x.2 < 3 ∨ (3 ≤ x.1 ∧ x.2 = 3)) := by
      intro ⟨i, j⟩ hx
      simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      omega
    set A : Finset ℕ := S.image f
    have hA_sub : A ⊆ gapSet 2 m.divisors := by
      intro d hd
      obtain ⟨⟨i, j⟩, hxS, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hi5, hj_c⟩ := hS_mem (i, j) hxS
      have hxd : f (i, j) ∈ m.divisors :=
        (pair_mem_divisors_iff h3p hq₂ hne).mpr ⟨i, by omega, j, by omega, rfl⟩
      have hlt_m : f (i, j) < m :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_lt_pow_right hq₂.one_lt (by omega)) (by positivity)
      refine Finset.mem_filter.mpr ⟨hxd, ⟨m, Nat.mem_divisors_self m hm_pos.ne', hlt_m⟩, ?_⟩
      intro y hyd hxy
      obtain ⟨i₁, hi₁, j₁, _, rfl⟩ := (pair_mem_divisors_iff h3p hq₂ hne).mp hyd
      dsimp only [f] at hxy ⊢
      have hw : i + 5 * j < i₁ + 5 * j₁ := by
        by_contra hge
        have hj₁_le : j₁ ≤ j := by omega
        have hle_y : 3 ^ i₁ * q₂ ^ j₁ ≤ 3 ^ i * q₂ ^ j := calc
          3 ^ i₁ * q₂ ^ j₁ ≤ 3 ^ (i + 5 * (j - j₁)) * q₂ ^ j₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
          _ = 3 ^ i * (3 ^ 5) ^ (j - j₁) * q₂ ^ j₁ := by rw [pow_add, pow_mul]
          _ ≤ 3 ^ i * q₂ ^ (j - j₁) * q₂ ^ j₁ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_lo.le _))
          _ = 3 ^ i * q₂ ^ j := by
            rw [mul_assoc, ← pow_add, show j - j₁ + j₁ = j by omega]
        omega
      by_cases hjj : j₁ ≤ j
      · set δ := j - j₁
        have hδ2 : δ ≤ 2 := by omega
        have hstep : 2 * q₂ ^ δ < 3 ^ (5 * δ + 1) := by
          interval_cases δ
          · norm_num
          · norm_num; omega
          · exact hq_2
        calc 2 * (3 ^ i * q₂ ^ j) = 2 * q₂ ^ δ * (3 ^ i * q₂ ^ j₁) := by
              rw [show q₂ ^ j = q₂ ^ δ * q₂ ^ j₁ by
                rw [← pow_add, show δ + j₁ = j by omega]]; ring
          _ < 3 ^ (5 * δ + 1) * (3 ^ i * q₂ ^ j₁) :=
            Nat.mul_lt_mul_of_pos_right hstep (by positivity)
          _ = 3 ^ (i + 5 * δ + 1) * q₂ ^ j₁ := by
            rw [← mul_assoc, ← pow_add, show 5 * δ + 1 + i = i + 5 * δ + 1 by omega]
          _ ≤ 3 ^ i₁ * q₂ ^ j₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      · calc 2 * (3 ^ i * q₂ ^ j) < 3 ^ (i + 1) * q₂ ^ j := by
              rw [pow_succ', ← mul_assoc]
              exact Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (by positivity)
          _ ≤ 3 ^ (i₁ + 5 * (j₁ - j)) * q₂ ^ j :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
          _ = 3 ^ i₁ * (3 ^ 5) ^ (j₁ - j) * q₂ ^ j := by rw [pow_add, pow_mul]
          _ ≤ 3 ^ i₁ * q₂ ^ (j₁ - j) * q₂ ^ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_lo.le _))
          _ = 3 ^ i₁ * q₂ ^ j₁ := by
            rw [mul_assoc, ← pow_add, show j₁ - j + j = j₁ by omega]
    set B : Finset ℕ := A.image (gapDual m)
    have hB_sub : B ⊆ gapSet 2 m.divisors := fun z hz => by
      obtain ⟨d, hdA, rfl⟩ := Finset.mem_image.mp hz
      exact (gapDual_spec hm_pos (hA_sub hdA)).1
    have hB_card : B.card = A.card := Finset.card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ heq => by
      rw [← (gapDual_spec hm_pos (hA_sub hd₁)).2.2.1, heq,
        (gapDual_spec hm_pos (hA_sub hd₂)).2.2.1])
    have hA_card : A.card = 17 := by
      rw [Finset.card_image_of_injective S hf_inj, hS_card]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨⟨i₂, j₂⟩, hx₂, rfl⟩ := Finset.mem_image.mp hzA
      obtain ⟨d, hdA, hdual⟩ := Finset.mem_image.mp hzB
      obtain ⟨⟨i₀, j₀⟩, hx₀, rfl⟩ := Finset.mem_image.mp hdA
      have hb₀ := hS_mem (i₀, j₀) hx₀
      have hb₂ := hS_mem (i₂, j₂) hx₂
      have hw_d : f (i₀, j₀) < 3 ^ i₀ * q₂ ^ (j₀ + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq₂.one_lt (by omega)) (by positivity)
      have hmem_up : 3 ^ i₀ * q₂ ^ (j₀ + 1) ∈ m.divisors :=
        (pair_mem_divisors_iff h3p hq₂ hne).mpr ⟨i₀, by omega, j₀ + 1, by omega, rfl⟩
      have hnd_le : nextDiv m (f (i₀, j₀)) ≤ 3 ^ 4 * q₂ ^ 4 :=
        le_trans ((nextDiv_spec (hA_sub hdA)).2.2.2 _ hmem_up hw_d)
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right hq₂.pos (by omega)))
      have hz_le : f (i₂, j₂) ≤ 3 ^ 4 * q₂ ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right hq₂.pos (by omega))
      have hnd_dvd : nextDiv m (f (i₀, j₀)) ∣ m :=
        Nat.dvd_of_mem_divisors (nextDiv_spec (hA_sub hdA)).1
      have hprod_eq : f (i₂, j₂) * nextDiv m (f (i₀, j₀)) = m := by
        rw [← hdual]; exact Nat.div_mul_cancel hnd_dvd
      have hprod_le : m ≤ (3 ^ 4 * q₂ ^ 3) * (3 ^ 4 * q₂ ^ 4) := by
        rw [← hprod_eq]; exact Nat.mul_le_mul hz_le hnd_le
      have hprod_lt : (3 ^ 4 * q₂ ^ 3) * (3 ^ 4 * q₂ ^ 4) < m := by
        dsimp only [m]
        rw [show (3 ^ 4 * q₂ ^ 3) * (3 ^ 4 * q₂ ^ 4) = 3 ^ 8 * q₂ ^ 7 by ring]
        exact Nat.mul_lt_mul_of_lt_of_le (by norm_num)
          (Nat.pow_le_pow_right hq₂.pos (by omega)) (by positivity)
      omega
    have hcard_ge : 34 ≤ (gapSet 2 m.divisors).card := calc
      34 = A.card + B.card := by rw [hB_card, hA_card]
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (gapSet 2 m.divisors).card := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    omega

private lemma odd_prime_le_37 {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (h37 : q ≤ 37) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨
      q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 := by
  interval_cases q <;> norm_num at *

private lemma prime_sq_prime_pow_blocks_ne {M p q k : ℕ} (_hM : 2 ≤ M) (hq : q.Prime)
    (hk3 : 3 ≤ k) (hkp2 : k < p ^ 2) :
    finsetBlocks M (q ^ (p ^ 2 - 1)).divisors ≠ k := by
  rw [finsetBlocks_prime_pow M hq]
  split_ifs <;> omega

private lemma even27_table_a {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1133) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1))
    (hwn : ¬ (q₁ = 11 ∧ q₂ = 103)) :
    finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
  rcases hq₁_in with rfl | rfl | rfl | rfl
  · have h2 : q₂ ≤ 4 * 3 ^ a := le_trans (show q₂ ≤ 377 by omega)
      (le_trans (by norm_num : 377 ≤ 4 * 3 ^ 16)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) ha₀)))
    have h1 := blocks_pair_eq_one (M := 4) (by omega) hq₁ hq₂ hlt.ne (by omega) h2
    exact Or.inl (by omega)
  · have hqmax : q₂ ≤ 226 := by omega
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 2 1 (by norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 109
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num))
    have hlo : 113 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num))
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 131
    · exact
      Or.inr (lb_int0 (M := 4) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 3 4 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 137 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 211
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 10 3 (by norm_num))
    have hlo : 223 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 223 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 4 1 (by norm_num))
  · have hqmax : q₂ ≤ 161 := by omega
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num))
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      Or.inr (lb_int1 (M := 4) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 1 13 13 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      Or.inr (lb_int0 (M := 4) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 2 6 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 9 4 (by norm_num))
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 127
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num))
    have hlo : 131 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 157 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 3 1 (by norm_num))
  · have hqmax : q₂ ≤ 103 := by omega
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num))
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 71
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num))
    have hlo : 73 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 72 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num))
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 101
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 6 2 1 (by norm_num))
    have hlo : 103 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 102 := by omega
      subst hqe; norm_num at hq₂
    have hhi : q₂ ≤ 103 := by omega
    exact absurd ⟨rfl, by omega⟩ hwn

private lemma even27_table_b {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 13 ∨ q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1133) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
  rcases hq₁_in with rfl | rfl | rfl | rfl | rfl | rfl
  · have hqmax : q₂ ≤ 87 := by omega
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 83 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num))
  · have hqmax : q₂ ≤ 66 := by omega
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      Or.inr (lb_int0 (M := 4) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 61 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num))
  · have hqmax : q₂ ≤ 59 := by omega
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 59 := by omega
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num))
  · have hqmax : q₂ ≤ 49 := by omega
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 47 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
  · have hqmax : q₂ ≤ 39 := by omega
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      Or.inr (lb_int0 (M := 4) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 37 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num))
  · have hqmax : q₂ ≤ 36 := by omega
    exfalso; interval_cases q₂ <;> norm_num at hq₂

private lemma odd27_table_3 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 3)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  subst hq₁_in
  have hqmax : q₂ ≤ 550 := by omega
  have hlo : 5 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 4 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 5
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 2 1 (by norm_num))
  have hlo : 7 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 6 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 7
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num))
  have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 11
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num))
  have hlo : 13 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 12 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 13
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num))
  have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 19
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num))
  have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 23
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num))
  have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 29
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 3 4 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 31 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 30 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 37
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 10 3 (by norm_num))
  have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 53
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 4 1 (by norm_num))
  have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 67
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 3 4 1 (by norm_num))
  have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 79
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 1 13 13 3
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
  have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 89
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 4 3 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 113
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 13 3 (by norm_num))
  have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 157
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 5 1 (by norm_num))
  have hlo : 163 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 197
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 2 5 1 (by norm_num))
  have hlo : 199 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 198 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 241
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 5 1 13 13 4
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))
  have hlo : 251 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 293
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 5 2 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 307 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 419
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 1 11 2 (by norm_num))
  have hlo : 421 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 420 := by omega
    subst hqe; norm_num at hq₂
  have hhi : q₂ ≤ 547 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 2 6 1 (by norm_num))

private lemma odd27_table_5 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 5)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  subst hq₁_in
  have hqmax : q₂ ≤ 330 := by omega
  have hlo : 7 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 6 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 7
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
  have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 11
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
  have hlo : 13 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 12 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 13
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num))
  have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 19
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num))
  have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 23
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 1 13 13 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 29
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 2 6 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 31 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 30 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 31
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 11 5 (by norm_num))
  have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 41
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num))
  have hlo : 43 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 42 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 47
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num))
  have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 53
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 5 2 6 17 2
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))
  have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 61
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 5 2 16 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 79
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num))
  have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 89
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num))
  have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 97
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 4 3 1 (by norm_num))
  have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 113
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 1 13 13 2
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
  have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 157
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 3 4 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 163 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 181
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 13 4 (by norm_num))
  have hlo : 191 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 211
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 10 3 (by norm_num))
  have hlo : 223 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 241
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 7 2 (by norm_num))
  have hlo : 251 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 277
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 7 2 6 19 3
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 7 := by omega
            interval_cases i <;> norm_num))
  have hlo : 281 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 311
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 7 1 19 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 313 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 312 := by omega
    subst hqe; norm_num at hq₂
  have hhi : q₂ ≤ 317 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 2 4 1 (by norm_num))

private lemma odd27_table_7 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 7)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  subst hq₁_in
  have hqmax : q₂ ≤ 235 := by omega
  have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 13
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num))
  have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 17
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
  have hlo : 19 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 18 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 19
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 3 4 14 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 23
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num))
  have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 31
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num))
  have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 37
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num))
  have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 47
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 1 13 13 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 59
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 2 6 13 0
      (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  have hlo : 61 ≤ q₂ := by
    by_contra h; have hqe : q₂ = 60 := by omega
    subst hqe; norm_num at hq₂
  by_cases hhi : q₂ ≤ 67
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 13 6 (by norm_num))
  have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 79
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 9 4 (by norm_num))
  have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 89
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num))
  have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 97
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num))
  have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 127
  · exact
    Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 5 2 6 17 2
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))
  have hlo : 131 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 167
  · exact
    Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 5 2 16 1
      (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  have hlo : 173 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 181
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num))
  have hlo : 191 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  by_cases hhi : q₂ ≤ 223
  · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num))
  have hlo : 227 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  have hhi : q₂ ≤ 233 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
  exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 4 3 1 (by norm_num))

private lemma odd27_table_11_13 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 11 ∨ q₁ = 13)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1))
    (hwn : ¬ (q₁ = 13 ∧ q₂ = 127)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  rcases hq₁_in with rfl | rfl
  · have hqmax : q₂ ≤ 150 := by omega
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num))
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 3 4 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 3 4 14 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 5 3 4 19 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 59
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 5 2 19 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 61 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 60 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num))
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num))
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 6 2 1 (by norm_num))
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 1 13 13 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 149 := by
      by_contra h; have hqe : q₂ = 150 := by omega
      subst hqe; norm_num at hq₂
    exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 2 6 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
  · have hqmax : q₂ ≤ 127 := by omega
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num))
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 3 4 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 4 3 17 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 3 4 14 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num))
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 71
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 5 3 4 19 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))
    have hlo : 73 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 72 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 83
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 5 2 19 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 89 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num))
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 103
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num))
    have hlo : 107 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num))
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 127 := by omega
    exact absurd ⟨rfl, by omega⟩ hwn

private lemma odd27_table_17_37 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31 ∨ q₁ = 37)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  rcases hq₁_in with rfl | rfl | rfl | rfl | rfl | rfl
  · have hqmax : q₂ ≤ 97 := by omega
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 3 4 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 4 3 17 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 3 4 14 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 97 := by omega
    exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num))
  · have hqmax : q₂ ≤ 86 := by omega
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 13 12 (by norm_num))
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 3 4 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 4 3 17 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num))
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 2 6 15 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 83 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 2 3 4 14 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))
  · have hqmax : q₂ ≤ 71 := by omega
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num))
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      Or.inr (lb_int1 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 4 3 4 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 71 := by omega
    exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 3 4 3 17 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))
  · have hqmax : q₂ ≤ 56 := by omega
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 53 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num))
  · have hqmax : q₂ ≤ 53 := by omega
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 11 10 (by norm_num))
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num))
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 53 := by omega
    exact Or.inl (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num))
  · have hqmax : q₂ ≤ 44 := by omega
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 43 := by
      by_contra h; have hqe : q₂ = 44 := by omega
      subst hqe; norm_num at hq₂
    exact
      Or.inr (lb_int0 (M := 2) (G := 14) hq₁ hq₂ hlo hhi ha₀ 1 1 13 13 0
        (by norm_num [Finset.sum_range_succ]) (by intro i hi; rw [show i = 0 by omega]; norm_num))

private lemma odd33_table_3_5 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 3 ∨ q₁ = 5)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1147) (ha₀ : 18 ≤ a) (hodd : Odd (a + 1))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 33 := by
  rcases hq₁_in with rfl | rfl
  · have hqmax : q₂ ≤ 382 := by omega
    have hlo : 5 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 4 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 5
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 2 1 (by norm_num)) (by omega)
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 3 5 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 10 3 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 4 1 (by norm_num)) (by omega)
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 3 4 1 (by norm_num)) (by omega)
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 73
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 15 4 4 1
        (by norm_num)) (by omega)).ne
    have hlo : 79 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 4 1 16 16 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 4 4 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 13 3 (by norm_num)) (by omega)
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 157
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 5 1 (by norm_num)) (by omega)
    have hlo : 163 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 197
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 2 5 1 (by norm_num)) (by omega)
    have hlo : 199 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 198 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 211
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 14 3 5 1
        (by norm_num)) (by omega)).ne
    have hlo : 223 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 241
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 5 1 16 16 4
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 251 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 277
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 5 3 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 281 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 293
    · exact blocks_three_281_293_ne33 hq₂ hlo hhi ha₀ hodd
    have hlo : 307 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 379 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 1 11 2 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 229 := by omega
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 2 8 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 1 16 16 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 15 7
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 3 5 2
        (by norm_num)) (by omega)).ne
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 73
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 8 3
        (by norm_num)) (by omega)).ne
    have hlo : 79 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num)) (by omega)
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 4 3 1 (by norm_num)) (by omega)
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 103
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 14 5 3 1
        (by norm_num)) (by omega)).ne
    have hlo : 107 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 1 16 16 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 149
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 3 5 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 151 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 150 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 167
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 16 5
        (by norm_num)) (by omega)).ne
    have hlo : 173 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 211
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 10 3 (by norm_num)) (by omega)
    have hlo : 223 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 229 := by omega
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 7 2 (by norm_num)) (by omega)

private lemma odd33_table_7_13 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1147) (ha₀ : 18 ≤ a) (hodd : Odd (a + 1))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 33 := by
  rcases hq₁_in with rfl | rfl | rfl
  · have hqmax : q₂ ≤ 163 := by omega
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 3 5 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 15 8 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 1 16 16 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 2 8 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 15 7
        (by norm_num)) (by omega)).ne
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 71
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 11 5 (by norm_num)) (by omega)
    have hlo : 73 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 72 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 9 4 (by norm_num)) (by omega)
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 3 5 2
        (by norm_num)) (by omega)).ne
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 127
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 5 2 8 19 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 131 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 139
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 5 3 18 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 149 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 163 := by omega
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 8 3
        (by norm_num)) (by omega)).ne
  · have hqmax : q₂ ≤ 104 := by omega
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 3 5 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 8 5
        (by norm_num)) (by omega)).ne
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 5 3 5 22 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 59
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 5 3 21 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 61 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 60 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num)) (by omega)
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num)) (by omega)
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 6 2 1 (by norm_num)) (by omega)
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 15 8 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 103 := by
      by_contra h; have hqe : q₂ = 104 := by omega
      subst hqe; norm_num at hq₂
    exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 1 16 16 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
  · have hqmax : q₂ ≤ 88 := by omega
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num)) (by omega)
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 4 4 19 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 2 8 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 2 3 5 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 59
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 8 5
        (by norm_num)) (by omega)).ne
    have hlo : 61 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 60 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 71
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 5 3 5 22 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 73 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 72 := by omega
      subst hqe; norm_num at hq₂
    have hhi : q₂ ≤ 83 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 5 3 21 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'

private lemma odd33_table_17_31 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1147) (ha₀ : 18 ≤ a) (hodd : Odd (a + 1))
    (hwn : ¬ (q₁ = 31 ∧ q₂ = 37))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 33 := by
  rcases hq₁_in with rfl | rfl | rfl | rfl | rfl
  · have hqmax : q₂ ≤ 67 := by omega
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 1 16 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 4 3 5 20 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 4 4 19 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 59
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 61 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 60 := by omega
      subst hqe; norm_num at hq₂
    have hhi : q₂ ≤ 67 := by omega
    exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 2 8 17 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
  · have hqmax : q₂ ≤ 60 := by omega
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 13 12 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 15) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 3 4 4 19 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 59 := by
      by_contra h; have hqe : q₂ = 60 := by omega
      subst hqe; norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 49 := by omega
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 47 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 5 4 4 23 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
  · have hqmax : q₂ ≤ 39 := by omega
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 17) hq₁ hq₂ hlo hhi ha₀ 1 1 16 16 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 37 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 37 := by omega
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 37 := by omega
    exact absurd ⟨rfl, by omega⟩ hwn

private lemma odd55_table_3_7 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 695) (ha₀ : 30 ≤ a) (hodd : Odd (a + 1))
    (hwn : ¬ (q₁ = 5 ∧ q₂ = 139))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 55 := by
  rcases hq₁_in with rfl | rfl | rfl
  · have hqmax : q₂ ≤ 231 := by omega
    have hlo : 5 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 4 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 5
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 2 1 (by norm_num)) (by omega)
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 19 6
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 7 2 (by norm_num)) (by omega)
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 2 4 1 (by norm_num)) (by omega)
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 3 4 1 (by norm_num)) (by omega)
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 73
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 15 4 4 1
        (by norm_num)) (by omega)).ne
    have hlo : 79 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 4 1 27 27 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 83
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 1 4 6 27 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 89 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 21 5
        (by norm_num)) (by omega)).ne
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 139
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 9 2 (by norm_num)) (by omega)
    have hlo : 149 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 197
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 2 5 1 (by norm_num)) (by omega)
    have hlo : 199 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 198 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 223
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 24 5 5 1
        (by norm_num)) (by omega)).ne
    have hlo : 227 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 229 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 5 1 27 27 4
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 5 := by omega
            interval_cases i <;> norm_num))).ne'
  · have hqmax : q₂ ≤ 139 := by omega
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 10 7 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 21 11 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 15 7
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 7 3 5 2
        (by norm_num)) (by omega)).ne
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 73
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 8 3
        (by norm_num)) (by omega)).ne
    have hlo : 79 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num)) (by omega)
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 4 3 1 (by norm_num)) (by omega)
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 109
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 20 7 3 1
        (by norm_num)) (by omega)).ne
    have hlo : 113 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 113
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 3 1 27 27 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 127 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 137
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 1 3 9 27 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 139 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 138 := by omega
      subst hqe; norm_num at hq₂
    have hhi : q₂ ≤ 139 := by omega
    exact absurd ⟨rfl, by omega⟩ hwn
  · have hqmax : q₂ ≤ 99 := by omega
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 3 9 28 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 19 10 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 1 27 27 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 1 2 13 27 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 15 7
        (by norm_num)) (by omega)).ne
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 71
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 11 5 (by norm_num)) (by omega)
    have hlo : 73 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 72 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 9 4 (by norm_num)) (by omega)
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 89
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 97 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)

private lemma odd55_table_11_23 {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 11 ∨ q₁ = 13 ∨ q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 695) (ha₀ : 30 ≤ a) (hodd : Odd (a + 1))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 55 := by
  rcases hq₁_in with rfl | rfl | rfl | rfl | rfl
  · have hqmax : q₂ ≤ 63 := by omega
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 3 9 28 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 8 5
        (by norm_num)) (by omega)).ne
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 8 5 5 3
        (by norm_num)) (by omega)).ne
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 61 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 7 4
        (by norm_num)) (by omega)).ne
  · have hqmax : q₂ ≤ 53 := by omega
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num)) (by omega)
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 3 4 6 33 2
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 3 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 10 7 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 3 9 28 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 53 := by omega
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 8 5
        (by norm_num)) (by omega)).ne
  · have hqmax : q₂ ≤ 40 := by omega
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 21 20
        (by norm_num)) (by omega)).ne
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 29
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 31 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 37 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
  · have hqmax : q₂ ≤ 36 := by omega
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 13 12 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 31 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 7 6 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 30 := by omega
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 29 := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)

private lemma odd55_p29_table {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13 ∨ q₁ = 17)
    (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 337) (ha₀ : 28 ≤ a) (hodd : Odd (a + 1))
    (hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≠ 55 := by
  rcases hq₁_in with rfl | rfl | rfl | rfl | rfl | rfl
  · have hqmax : q₂ ≤ 112 := by omega
    have hlo : 5 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 4 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 5
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 2 1 (by norm_num)) (by omega)
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 3 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 8 3 3 1 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 19 6
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 1 7 2 (by norm_num)) (by omega)
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 61
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 2 4 1 (by norm_num)) (by omega)
    have hlo : 67 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 67
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 3 4 1 (by norm_num)) (by omega)
    have hlo : 71 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 73
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 15 4 4 1
        (by norm_num)) (by omega)).ne
    have hlo : 79 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 79
    · exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 4 1 27 27 3
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 4 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 83 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 83
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 1 4 6 27 0
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; rw [show i = 0 by omega]; norm_num))).ne'
    have hlo : 89 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 97
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 21 5
        (by norm_num)) (by omega)).ne
    have hlo : 101 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 109 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 1 9 2 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 67 := by omega
    have hlo : 7 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 6 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 7
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 11
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 10 7 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 21 11 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 15 7
        (by norm_num)) (by omega)).ne
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 41
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 7 3 (by norm_num)) (by omega)
    have hlo : 43 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 42 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 47
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 2 1 5 2 (by norm_num)) (by omega)
    have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 53
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 7 3 5 2
        (by norm_num)) (by omega)).ne
    have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 67 := by omega
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 2 8 3
        (by norm_num)) (by omega)).ne
  · have hqmax : q₂ ≤ 48 := by omega
    have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 7 5 3 2
        (by norm_num)) (by omega)).ne
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      (lt_of_lt_of_le (by omega) (lb_int0 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 3 9 28 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 5 3 (by norm_num)) (by omega)
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 31
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 5 3 2 1 (by norm_num)) (by omega)
    have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 37
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 9 5 2 1 (by norm_num)) (by omega)
    have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 43
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 19 10 2 1
        (by norm_num)) (by omega)).ne
    have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 47 := by
      by_contra h; have hqe : q₂ = 48 := by omega
      subst hqe; norm_num at hq₂
    exact
      (lt_of_lt_of_le (by omega) (lb_int1 (M := 2) (G := 28) hq₁ hq₂ hlo hhi ha₀ 2 1 27 27 1
        (by norm_num [Finset.sum_range_succ])
        (by intro i hi; have _ : i < 2 := by omega
            interval_cases i <;> norm_num))).ne'
  · have hqmax : q₂ ≤ 30 := by omega
    have hlo : 13 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 12 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 13
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 12 11 (by norm_num)) (by omega)
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 23
    · exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 5 4 4 3
        (by norm_num)) (by omega)).ne
    have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 29 := by
      by_contra h; have hqe : q₂ = 30 := by omega
      subst hqe; norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 4 3 3 2 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 25 := by omega
    have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    by_cases hhi : q₂ ≤ 17
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num)) (by omega)
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    by_cases hhi : q₂ ≤ 19
    · exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)) (by omega)
    have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    have hhi : q₂ ≤ 23 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
    exact
      absurd (ub_int (M := 2) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)) (by omega)
  · have hqmax : q₂ ≤ 19 := by omega
    have hlo : 19 ≤ q₂ := by
      by_contra h; have hqe : q₂ = 18 := by omega
      subst hqe; norm_num at hq₂
    have hhi : q₂ ≤ 19 := by omega
    exact
      (lt_of_le_of_lt (ub_int (M := 2) (G := 26) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 21 20
        (by norm_num)) (by omega)).ne

private lemma even27_ge29_classify {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1133) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1))
    (hge : 27 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors) :
    q₁ ≤ 7 ∨ (q₁ = 11 ∧ q₂ = 103) ∨ (q₁ = 17 ∧ q₂ = 19) ∨ (q₁ = 29 ∧ q₂ = 31) := by
  by_cases h7 : q₁ ≤ 7
  · exact Or.inl h7
  · have hq31 : q₁ ≤ 31 := by
      by_contra hgt
      have h37 : 37 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
      nlinarith
    have hq_in : q₁ = 11 ∨ q₁ = 13 ∨ q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31 := by
      interval_cases q₁ <;> norm_num at *
    have hub : ¬ (q₁ = 11 ∧ q₂ = 103) → ¬ (q₁ = 17 ∧ q₂ = 19) → ¬ (q₁ = 29 ∧ q₂ = 31) →
        finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 := by
      intro h11 h17 h29
      rcases hq_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hqmax : q₂ ≤ 103 := by omega
        have hlo : 13 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 12 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 13
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 8 7 (by norm_num)
        have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 23
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)
        have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 31
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num)
        have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 71
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)
        have hlo : 73 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 72 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 89
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 7 4 2 1 (by norm_num)
        have hlo : 97 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 101
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 11 6 2 1 (by norm_num)
        have hlo : 103 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 102 := by omega
          subst hqe; norm_num at hq₂
        have hhi : q₂ ≤ 103 := by omega
        exact
          absurd ⟨rfl, by omega⟩ h11
      · have hqmax : q₂ ≤ 87 := by omega
        have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 19
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)
        have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 29
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)
        have hlo : 31 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 30 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 43
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num)
        have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        have hhi : q₂ ≤ 83 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        exact
          ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 3 2 2 1 (by norm_num)
      · have hqmax : q₂ ≤ 66 := by omega
        have hlo : 19 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 18 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 19
        · exact
            absurd ⟨rfl, by omega⟩ h17
        have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 29
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 6 5 (by norm_num)
        have hlo : 31 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 30 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 43
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)
        have hlo : 47 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        have hhi : q₂ ≤ 61 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        exact
          ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num)
      · have hqmax : q₂ ≤ 59 := by omega
        have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 23
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num)
        have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 37
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)
        have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 47
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 4 3 (by norm_num)
        have hlo : 53 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        have hhi : q₂ ≤ 59 := by omega
        exact
          ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 3 2 (by norm_num)
      · have hqmax : q₂ ≤ 49 := by omega
        have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        by_cases hhi : q₂ ≤ 31
        · exact
            ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 9 8 (by norm_num)
        have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        have hhi : q₂ ≤ 47 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        exact
          ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 5 4 (by norm_num)
      · have hqmax : q₂ ≤ 39 := by omega
        have hlo : 31 ≤ q₂ := by
          by_contra h; have hqe : q₂ = 30 := by omega
          subst hqe; norm_num at hq₂
        by_cases hhi : q₂ ≤ 31
        · exact
            absurd ⟨rfl, by omega⟩ h29
        have hlo : 37 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        have hhi : q₂ ≤ 37 := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
        exact
          ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha₀ hodd 1 1 10 9 (by norm_num)
      · have : q₂ ≤ 36 := by omega
        exfalso; interval_cases q₂ <;> norm_num at hq₂
    by_cases h11 : q₁ = 11 ∧ q₂ = 103
    · exact Or.inr (Or.inl h11)
    by_cases h17 : q₁ = 17 ∧ q₂ = 19
    · exact Or.inr (Or.inr (Or.inl h17))
    by_cases h29 : q₁ = 29 ∧ q₂ = 31
    · exact Or.inr (Or.inr (Or.inr h29))
    exact absurd (hub h11 h17 h29) (by omega)

private lemma even_pair_mk {e q₁ q₂ p : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hp : p.Prime) :
    2 ^ e * (q₁ * q₂) ^ (p - 1) ∈
      TSet (p ^ 2) (finsetBlocks (2 ^ (e + 1)) (q₁ ^ (p - 1) * q₂ ^ (p - 1)).divisors) := by
  have hm_odd : Odd ((q₁ * q₂) ^ (p - 1)) :=
    ((hq₁.odd_of_ne_two (by omega)).mul (hq₂.odd_of_ne_two (by omega))).pow
  have hmul : (q₁ * q₂) ^ (p - 1) = q₁ ^ (p - 1) * q₂ ^ (p - 1) := mul_pow q₁ q₂ (p - 1)
  refine ⟨Nat.mul_pos (by positivity) hm_odd.pos, ?_, ?_⟩
  · rw [oddDivisorCount_two_pow_mul e hm_odd, hmul, pair_divisors_card hq₁ hq₂ hlt.ne,
      show p - 1 + 1 = p by have := hp.two_le; omega]
  · rw [twoDenseBlocks_two_pow_mul e hm_odd, hmul]

private lemma odd_pair_mk {q₁ q₂ p : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hp : p.Prime) :
    (q₁ * q₂) ^ (p - 1) ∈
      oddTSet (p ^ 2) (finsetBlocks 2 (q₁ ^ (p - 1) * q₂ ^ (p - 1)).divisors) := by
  have hm_odd : Odd ((q₁ * q₂) ^ (p - 1)) :=
    ((hq₁.odd_of_ne_two (by omega)).mul (hq₂.odd_of_ne_two (by omega))).pow
  have hmem := even_pair_mk (e := 0) hq₁ hq₂ h3 hlt hp
  simp only [pow_zero, one_mul, zero_add, pow_one] at hmem
  exact ⟨hm_odd, hmem.2.1, hmem.2.2⟩

private lemma odd27_ne {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hP : q₁ * q₂ ≤ 1651) (ha₀ : 16 ≤ a) (hodd : Odd (a + 1))
    (hwn : ¬ (q₁ = 13 ∧ q₂ = 127)) :
    finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors ≤ 25 ∨
      29 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by
  have h37 : q₁ ≤ 37 := by
    by_contra hgt
    have h41 : 41 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
    nlinarith
  rcases odd_prime_le_37 hq₁ h3 h37 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact odd27_table_3 hq₁ hq₂ rfl hlt hP ha₀ hodd
  · exact odd27_table_5 hq₁ hq₂ rfl hlt hP ha₀ hodd
  · exact odd27_table_7 hq₁ hq₂ rfl hlt hP ha₀ hodd
  · exact odd27_table_11_13 hq₁ hq₂ (Or.inl rfl) hlt hP ha₀ hodd hwn
  · exact odd27_table_11_13 hq₁ hq₂ (Or.inr rfl) hlt hP ha₀ hodd hwn
  · exact odd27_table_17_37 hq₁ hq₂ (Or.inl rfl) hlt hP ha₀ hodd
  · exact odd27_table_17_37 hq₁ hq₂ (Or.inr (Or.inl rfl)) hlt hP ha₀ hodd
  · exact odd27_table_17_37 hq₁ hq₂ (Or.inr (Or.inr (Or.inl rfl))) hlt hP ha₀ hodd
  · exact odd27_table_17_37 hq₁ hq₂ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hlt hP ha₀ hodd
  · exact odd27_table_17_37 hq₁ hq₂
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hlt hP ha₀ hodd
  · exact odd27_table_17_37 hq₁ hq₂
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hlt hP ha₀ hodd

/-- **Exact column-27 prime-square formula (first counterexample column to Conjecture (1)).**
For every prime `p ≥ 17`, `T(p^2, 27) = 2 * 1133^(p - 1) = 2 * 11^(p - 1) * 103^(p - 1)` (even),
whereas the least odd integer with `p^2` divisors and `27` maximal `2`-dense divisor blocks is
`oddT(p^2, 27) = 1651^(p - 1) = 13^(p - 1) * 127^(p - 1)`. In particular, at `p = 17` (`n = 289`),
`T(289, 27) = 2 * 1133^16` is even. -/
theorem col27_prime_square_exact (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p) :
    T (p ^ 2) 27 = 2 * 1133 ^ (p - 1) ∧ Even (T (p ^ 2) 27) ∧
      oddT (p ^ 2) 27 = 1651 ^ (p - 1) := by
  set a := p - 1 with ha_def
  have ha16 : 16 ≤ a := by omega
  have hodd : Odd (a + 1) := by
    rw [show a + 1 = p by omega]; exact hp.odd_of_ne_two (by omega)
  have hodd_eq : oddT (p ^ 2) 27 = 1651 ^ a := by
    have hblk : finsetBlocks 2 (13 ^ a * 127 ^ a).divisors = 27 :=
      blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 2 6 (by omega) (by norm_num)
    have hmem : 1651 ^ a ∈ oddTSet (p ^ 2) 27 := by
      have h := odd_pair_mk (q₁ := 13) (q₂ := 127) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [show 13 * 127 = 1651 by norm_num, hblk] at h
    rw [oddT_eq_iff hmem]
    rintro w ⟨hw_odd, hw_n, hw_k⟩
    rw [oddDivisorCount_odd hw_odd] at hw_n
    rw [twoDenseBlocks_eq_finsetBlocks] at hw_k
    rcases odd_divisors_card_eq_prime_sq hw_odd hp hw_n with
      ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
    · exact absurd hw_k (prime_sq_prime_pow_blocks_ne (by omega) hqp (by omega) (by nlinarith))
    · rw [← ha_def] at hw_k ⊢
      rw [← mul_pow]
      by_contra hlt_w
      have hP : q₁ * q₂ < 1651 := by
        by_contra hge; exact hlt_w (Nat.pow_le_pow_left (by omega) a)
      have hwn : ¬ (q₁ = 13 ∧ q₂ = 127) := fun ⟨h1, h2⟩ => by subst h1; subst h2; omega
      rcases odd27_ne hq₁ hq₂ h3 hlt hP.le ha16 hodd hwn with h | h <;> omega
  have hT_eq : T (p ^ 2) 27 = 2 * 1133 ^ a := by
    have hblk : finsetBlocks 4 (11 ^ a * 103 ^ a).divisors = 27 :=
      blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 2 6 (by omega) (by norm_num)
    have hmem : 2 * 1133 ^ a ∈ TSet (p ^ 2) 27 := by
      have h := even_pair_mk (e := 1) (q₁ := 11) (q₂ := 103) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [pow_one, show 11 * 103 = 1133 by norm_num,
        show 2 ^ (1 + 1) = 4 by norm_num, hblk] at h
    rw [T_eq_iff hmem]
    rintro v ⟨hv_pos, hv_n, hv_k⟩
    obtain ⟨e, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hv_pos
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · simp only [pow_zero, one_mul] at hv_n hv_k ⊢
      have hle_odd : 1651 ^ a ≤ m := by
        rw [← hodd_eq]; exact Nat.sInf_le ⟨hm_odd, hv_n, hv_k⟩
      have h2_lt : 2 * 1133 ^ a < 1651 ^ a := calc
        2 * 1133 ^ a = (2 * 1133 ^ 16) * 1133 ^ (a - 16) := by
          rw [mul_assoc, ← pow_add, show 16 + (a - 16) = a by omega]
        _ < 1651 ^ 16 * 1651 ^ (a - 16) := Nat.mul_lt_mul_of_lt_of_le
          (by norm_num : 2 * 1133 ^ 16 < 1651 ^ 16)
          (Nat.pow_le_pow_left (by norm_num) _) (by positivity)
        _ = 1651 ^ a := by rw [← pow_add, show 16 + (a - 16) = a by omega]
      omega
    · rw [oddDivisorCount_two_pow_mul e hm_odd] at hv_n
      rw [twoDenseBlocks_two_pow_mul e hm_odd] at hv_k
      rcases odd_divisors_card_eq_prime_sq hm_odd hp hv_n with
        ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
      · exfalso
        refine prime_sq_prime_pow_blocks_ne (M := 2 ^ (e + 1)) ?_ hqp (by omega)
          (by nlinarith) hv_k
        exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      · by_contra hlt_v
        rw [← ha_def, ← mul_pow] at hlt_v
        rw [← ha_def] at hv_k
        have h2e : 2 ≤ 2 ^ e := by simpa using Nat.pow_le_pow_right (by omega) he1
        have hP : q₁ * q₂ ≤ 1133 := by
          by_contra hgt
          have : 1133 ^ a < (q₁ * q₂) ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
          have : 2 * 1133 ^ a < 2 ^ e * (q₁ * q₂) ^ a :=
            Nat.mul_lt_mul_of_le_of_lt h2e this (by positivity)
          omega
        rcases eq_or_lt_of_le (show 1 ≤ e by omega) with rfl | he2
        · simp only [pow_one, show 2 ^ (1 + 1) = 4 by norm_num] at hv_k hlt_v
          have hwn : ¬ (q₁ = 11 ∧ q₂ = 103) :=
            fun ⟨h1, h2⟩ => by subst h1; subst h2; norm_num at hlt_v
          have hq31 : q₁ ≤ 31 := by
            by_contra hgt
            have : 37 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
            nlinarith
          have hq_in : (q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11) ∨
              (q₁ = 13 ∨ q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31) := by
            interval_cases q₁ <;> norm_num at *
          rcases hq_in with hqa | hqb
          · rcases even27_table_a hq₁ hq₂ hqa hlt hP ha16 hodd hwn with h | h <;> omega
          · rcases even27_table_b hq₁ hq₂ hqb hlt hP ha16 hodd with h | h <;> omega
        · have hM8 : 8 ≤ 2 ^ (e + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          have h4_ge : 27 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
            rw [← hv_k]; exact finsetBlocks_anti (by omega) _
          have h8_ge : 27 ≤ finsetBlocks 8 (q₁ ^ a * q₂ ^ a).divisors := by
            rw [← hv_k]; exact finsetBlocks_anti hM8 _
          rcases even27_ge29_classify hq₁ hq₂ h3 hlt hP ha16 hodd h4_ge with
            h7 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h2le : q₂ ≤ 8 * q₁ ^ a := calc
              q₂ ≤ 1133 := by nlinarith
              _ ≤ 8 * 3 ^ 16 := by norm_num
              _ ≤ 8 * q₁ ^ a := Nat.mul_le_mul_left 8
                (le_trans (Nat.pow_le_pow_left h3 16) (Nat.pow_le_pow_right hq₁.pos ha16))
            have h1 := blocks_pair_eq_one (M := 8) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
            omega
          · have : 4 ≤ 2 ^ e :=
              le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) he2)
            have : 2 * 1133 ^ a < 2 ^ e * (11 * 103) ^ a := by
              rw [show 11 * 103 = 1133 by norm_num]
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            omega
          · have hub8 := ub_int (M := 8) (G := 7) hq₁ hq₂ (le_refl 19) (le_refl 19)
              ha16 hodd 1 1 8 7 (by norm_num)
            omega
          · rcases eq_or_lt_of_le (show 2 ≤ e by omega) with rfl | he3
            · simp only [show 2 ^ (2 + 1) = 8 by norm_num] at hv_k
              have hlb8 := lb_int0 (M := 8) (G := 16) hq₁ hq₂ (le_refl 31) (le_refl 31)
                ha16 1 1 15 15 0 (by norm_num [Finset.sum_range_succ])
                (by intro i hi; rw [show i = 0 by omega]; norm_num)
              omega
            · have hM16 : 16 ≤ 2 ^ (e + 1) :=
                le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
              have h16_ge : 27 ≤ finsetBlocks 16 (29 ^ a * 31 ^ a).divisors := by
                rw [← hv_k]; exact finsetBlocks_anti hM16 _
              have hub16 := ub_int (M := 16) (G := 9) hq₁ hq₂ (le_refl 31) (le_refl 31)
                ha16 hodd 1 1 10 9 (by norm_num)
              omega
  exact ⟨hT_eq, ⟨1133 ^ a, by rw [hT_eq, two_mul]⟩, hodd_eq⟩

/-- **Sharpness of column `27` on prime-square rows.** For every prime `p ≥ 17` and every
`3 ≤ k ≤ 26` with `T(p^2, k) > 0`, `T(p^2, k)` is odd. Thus `k = 27` is the exact least
counterexample column to Hoft's Conjecture (1) on all prime-square rows `p^2` (`p ≥ 17`). -/
theorem prime_square_odd_below_27 (p k : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p)
    (hk3 : 3 ≤ k) (hk26 : k ≤ 26) (hpos : 0 < T (p ^ 2) k) :
    Odd (T (p ^ 2) k) := by
  set a := p - 1 with ha_def
  have ha16 : 16 ≤ a := by omega
  have hodd : Odd (a + 1) := by
    rw [show a + 1 = p by omega]; exact hp.odd_of_ne_two (by omega)
  have hk_odd : Odd k := by
    by_contra hno
    have hkev : Even k := Nat.not_odd_iff_even.mp hno
    have hp2_odd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
    have hz := vanishing_and_prime_rows.2.1 (p ^ 2) k hp2_odd hkev
    omega
  have hev_ub : ∀ {q₁ q₂ : ℕ}, q₁.Prime → q₂.Prime → 3 ≤ q₁ → q₁ < q₂ → q₁ * q₂ < 291 →
      (q₁ * q₂ < 77 → finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 3) ∧
      (q₁ * q₂ < 95 → finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 5) ∧
      finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors ≤ 15 := by
    intro q₁ q₂ hq₁ hq₂ h3 hlt hP
    have h13 : q₁ ≤ 13 := by
      by_contra hgt
      have : 17 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
      nlinarith
    have hq_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13 := by
      interval_cases q₁ <;> norm_num at *
    rcases hq_in with rfl | rfl | rfl | rfl | rfl
    · have h2le : q₂ ≤ 4 * 3 ^ a := calc
        q₂ ≤ 97 := by omega
        _ ≤ 4 * 3 ^ 16 := by norm_num
        _ ≤ 4 * 3 ^ a := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) ha16)
      have h1 := blocks_pair_eq_one (M := 4) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
      exact ⟨fun _ => by omega, fun _ => by omega, by omega⟩
    · have hlo : 7 ≤ q₂ := by
        by_contra h; have hqe : q₂ = 6 := by omega
        subst hqe; norm_num at hq₂
      by_cases hhi : q₂ ≤ 19
      · have hb := ub_int (M := 4) (G := 1) hq₁ hq₂ hlo hhi ha16 hodd 1 1 2 1 (by norm_num)
        exact ⟨fun _ => hb, fun _ => by omega, by omega⟩
      have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      have hhi_top : q₂ ≤ 53 := by
        have : q₂ ≤ 58 := by omega
        by_contra h; interval_cases q₂ <;> norm_num at hq₂
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      by_cases hhi : q₂ ≤ 23
      · exact
          ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi ha16 hodd 5 3 2 1 (by norm_num)
      have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      exact
        ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi_top ha16 hodd 2 1 5 2 (by norm_num)
    · have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      by_cases hhi : q₂ ≤ 11
      · have hb := ub_int (M := 4) (G := 2) hq₁ hq₂ hlo hhi ha16 hodd 1 1 3 2 (by norm_num)
        exact ⟨fun _ => by omega, fun _ => hb, by omega⟩
      have hlo : 13 ≤ q₂ := by
        by_contra h; have hqe : q₂ = 12 := by omega
        subst hqe; norm_num at hq₂
      by_cases hhi : q₂ ≤ 23
      · have hb := ub_int (M := 4) (G := 1) hq₁ hq₂ hlo hhi ha16 hodd 1 1 2 1 (by norm_num)
        exact ⟨fun _ => hb, fun _ => by omega, by omega⟩
      have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      have hhi_top : q₂ ≤ 41 := by omega
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      by_cases hhi : q₂ ≤ 37
      · exact
          ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi ha16 hodd 3 2 2 1 (by norm_num)
      have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      exact
        ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi_top ha16 hodd 7 4 2 1 (by norm_num)
    · have hlo : 13 ≤ q₂ := by
        by_contra h; have hqe : q₂ = 12 := by omega
        subst hqe; norm_num at hq₂
      have hhi_top : q₂ ≤ 23 := by
        have : q₂ ≤ 26 := by omega
        by_contra h; interval_cases q₂ <;> norm_num at hq₂
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      by_cases hhi : q₂ ≤ 13
      · exact
          ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi ha16 hodd 1 1 8 7 (by norm_num)
      have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      exact
        ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi_top ha16 hodd 1 1 4 3 (by norm_num)
    · have hlo : 17 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
      have hhi_top : q₂ ≤ 19 := by
        have : q₂ ≤ 22 := by omega
        by_contra h; interval_cases q₂ <;> norm_num at hq₂
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      exact
        ub_int (M := 4) (G := 7) hq₁ hq₂ hlo hhi_top ha16 hodd 1 1 6 5 (by norm_num)
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · exact (col3_classification_and_odd (p ^ 2) (by nlinarith)).2.1 hpos
  have hwit : ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ 3 ≤ r₁ ∧ r₁ < r₂ ∧
      finsetBlocks 2 (r₁ ^ a * r₂ ^ a).divisors = k ∧
      ((k ≤ 13 ∧ r₁ * r₂ ≤ 77) ∨ (15 ≤ k ∧ k ≤ 19 ∧ r₁ * r₂ ≤ 95) ∨
        (21 ≤ k ∧ r₁ * r₂ ≤ 291)) := by
    rcases hk_odd with ⟨j, rfl⟩
    have hj2 : 2 ≤ j := by omega
    have hj12 : j ≤ 12 := by omega
    interval_cases j
    · exact ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 3 0 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 2 1 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 2 1 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 3 1 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 2 2 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 2 3 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 3 2 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 3 2 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 2 4 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 1 10 (by omega) (by norm_num),
        by norm_num⟩
    · exact ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num,
        blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 4 2 (by omega) (by norm_num),
        by norm_num⟩
  obtain ⟨r₁, r₂, hr₁, hr₂, hr3, hrlt, hrk, htier⟩ := hwit
  have hr_mem : (r₁ * r₂) ^ a ∈ TSet (p ^ 2) k := by
    have h := even_pair_mk (e := 0) hr₁ hr₂ hr3 hrlt hp
    rwa [pow_zero, one_mul, zero_add, pow_one, hrk] at h
  have hT_le : T (p ^ 2) k ≤ (r₁ * r₂) ^ a := T_le_of_mem hr_mem
  obtain ⟨hT_pos, hT_n, hT_k⟩ := T_mem_of_nonempty (T_pos_iff.mp hpos)
  obtain ⟨e, m, hm_odd, hT_eq⟩ := exists_eq_two_pow_mul_odd hT_pos
  rw [hT_eq] at hT_n hT_k hT_le ⊢
  rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
  · simpa using hm_odd
  · exfalso
    rw [oddDivisorCount_two_pow_mul e hm_odd] at hT_n
    rw [twoDenseBlocks_two_pow_mul e hm_odd] at hT_k
    have hM4 : 4 ≤ 2 ^ (e + 1) :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    rcases odd_divisors_card_eq_prime_sq hm_odd hp hT_n with
      ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
    · exact prime_sq_prime_pow_blocks_ne (by omega) hqp hk3 (by nlinarith) hT_k
    · have hP_lt : q₁ * q₂ < r₁ * r₂ := by
        by_contra hge
        have h1 : (r₁ * r₂) ^ a ≤ (q₁ * q₂) ^ a := Nat.pow_le_pow_left (by omega) a
        have h2 : 2 ≤ 2 ^ e := by simpa using Nat.pow_le_pow_right (by omega) he1
        rw [← ha_def, ← mul_pow] at hT_le
        have : (r₁ * r₂) ^ a < 2 ^ e * (q₁ * q₂) ^ a := calc
          (r₁ * r₂) ^ a < 2 * (r₁ * r₂) ^ a :=
            lt_two_mul_self (Nat.pow_pos (Nat.mul_pos hr₁.pos hr₂.pos))
          _ ≤ 2 ^ e * (q₁ * q₂) ^ a := Nat.mul_le_mul h2 h1
        omega
      have hk_le4 : k ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
        rw [← ha_def] at hT_k; rw [← hT_k]; exact finsetBlocks_anti hM4 _
      obtain ⟨hub3, hub5, hub15⟩ := hev_ub hq₁ hq₂ h3 hlt (by omega)
      rcases htier with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
      · have := hub3 (by omega); omega
      · have := hub5 (by omega); omega
      · omega

/-- **Exact column-33 prime-square formula.** For every prime `p ≥ 19`,
`T(p^2, 33) = 2 * 371^(p - 1) = 2 * 7^(p - 1) * 53^(p - 1)` (even), whereas
`oddT(p^2, 33) = 1147^(p - 1) = 31^(p - 1) * 37^(p - 1)`. In particular, the even-to-odd ratio
`T(p^2, 33) / oddT(p^2, 33) = 2 * (371 / 1147)^(p - 1)` decays exponentially to `0`. -/
theorem col33_prime_square_exact (p : ℕ) (hp : p.Prime) (hp19 : 19 ≤ p) :
    T (p ^ 2) 33 = 2 * 371 ^ (p - 1) ∧ Even (T (p ^ 2) 33) ∧
      oddT (p ^ 2) 33 = 1147 ^ (p - 1) := by
  set a := p - 1 with ha_def
  have ha18 : 18 ≤ a := by omega
  have hodd : Odd (a + 1) := by
    rw [show a + 1 = p by omega]; exact hp.odd_of_ne_two (by omega)
  have hodd_eq : oddT (p ^ 2) 33 = 1147 ^ a := by
    have hblk : finsetBlocks 2 (31 ^ a * 37 ^ a).divisors = 33 :=
      blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 1 15 (by omega) (by norm_num)
    have hmem : 1147 ^ a ∈ oddTSet (p ^ 2) 33 := by
      have h := odd_pair_mk (q₁ := 31) (q₂ := 37) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [show 31 * 37 = 1147 by norm_num, hblk] at h
    rw [oddT_eq_iff hmem]
    rintro w ⟨hw_odd, hw_n, hw_k⟩
    rw [oddDivisorCount_odd hw_odd] at hw_n
    rw [twoDenseBlocks_eq_finsetBlocks] at hw_k
    rcases odd_divisors_card_eq_prime_sq hw_odd hp hw_n with
      ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
    · exact absurd hw_k (prime_sq_prime_pow_blocks_ne (by omega) hqp (by omega) (by nlinarith))
    · rw [← ha_def] at hw_k ⊢
      rw [← mul_pow]
      by_contra hlt_w
      have hP : q₁ * q₂ < 1147 := by
        by_contra hge; exact hlt_w (Nat.pow_le_pow_left (by omega) a)
      have hwn : ¬ (q₁ = 31 ∧ q₂ = 37) := fun ⟨h1, h2⟩ => by subst h1; subst h2; omega
      have hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by omega
      have h31 : q₁ ≤ 31 := by
        by_contra hgt
        have : 37 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
        nlinarith
      have hq_in : (q₁ = 3 ∨ q₁ = 5) ∨ (q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13) ∨
          (q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23 ∨ q₁ = 29 ∨ q₁ = 31) := by
        interval_cases q₁ <;> norm_num at *
      rcases hq_in with h1 | h2 | h3'
      · exact odd33_table_3_5 hq₁ hq₂ h1 hlt hP.le ha18 hodd hgt25 hw_k
      · exact odd33_table_7_13 hq₁ hq₂ h2 hlt hP.le ha18 hodd hgt25 hw_k
      · exact odd33_table_17_31 hq₁ hq₂ h3' hlt hP.le ha18 hodd hwn hgt25 hw_k
  have hT_eq : T (p ^ 2) 33 = 2 * 371 ^ a := by
    have hblk : finsetBlocks 4 (7 ^ a * 53 ^ a).divisors = 33 :=
      blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 2 7 (by omega) (by norm_num)
    have hmem : 2 * 371 ^ a ∈ TSet (p ^ 2) 33 := by
      have h := even_pair_mk (e := 1) (q₁ := 7) (q₂ := 53) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [pow_one, show 7 * 53 = 371 by norm_num,
        show 2 ^ (1 + 1) = 4 by norm_num, hblk] at h
    rw [T_eq_iff hmem]
    rintro v ⟨hv_pos, hv_n, hv_k⟩
    obtain ⟨e, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hv_pos
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · simp only [pow_zero, one_mul] at hv_n hv_k ⊢
      have hle_odd : 1147 ^ a ≤ m := by
        rw [← hodd_eq]; exact Nat.sInf_le ⟨hm_odd, hv_n, hv_k⟩
      have h2_lt : 2 * 371 ^ a < 1147 ^ a := by
        have h1 : 2 < 3 ^ a := lt_of_lt_of_le (by norm_num : 2 < 3 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega))
        calc 2 * 371 ^ a < 3 ^ a * 371 ^ a := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 1113 ^ a := by rw [← mul_pow]; norm_num
          _ ≤ 1147 ^ a := Nat.pow_le_pow_left (by norm_num) a
      omega
    · rw [oddDivisorCount_two_pow_mul e hm_odd] at hv_n
      rw [twoDenseBlocks_two_pow_mul e hm_odd] at hv_k
      rcases odd_divisors_card_eq_prime_sq hm_odd hp hv_n with
        ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
      · exfalso
        refine prime_sq_prime_pow_blocks_ne (M := 2 ^ (e + 1)) ?_ hqp (by omega)
          (by nlinarith) hv_k
        exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      · by_contra hlt_v
        rw [← ha_def, ← mul_pow] at hlt_v
        rw [← ha_def] at hv_k
        have h2e : 2 ≤ 2 ^ e := by simpa using Nat.pow_le_pow_right (by omega) he1
        have hP : q₁ * q₂ ≤ 371 := by
          by_contra hgt
          have : 371 ^ a < (q₁ * q₂) ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
          have : 2 * 371 ^ a < 2 ^ e * (q₁ * q₂) ^ a :=
            Nat.mul_lt_mul_of_le_of_lt h2e this (by positivity)
          omega
        have h4_ge : 33 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
          rw [← hv_k]
          exact finsetBlocks_anti
            (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))) _
        have hq7 : q₁ ≤ 7 := by
          rcases even27_ge29_classify hq₁ hq₂ h3 hlt (by omega) (by omega) hodd (by omega) with
            h7 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h7
          · omega
          · have hub := ub_int (M := 4) (G := 14) hq₁ hq₂ (le_refl 19) (le_refl 19)
              ha18 hodd 1 1 15 14 (by norm_num)
            omega
          · omega
        rcases eq_or_lt_of_le (show 1 ≤ e by omega) with rfl | he2
        · simp only [pow_one, show 2 ^ (1 + 1) = 4 by norm_num] at hv_k hlt_v
          have hq_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 := by
            interval_cases q₁ <;> norm_num at *
          rcases hq_in with rfl | rfl | rfl
          · have h2le : q₂ ≤ 4 * 3 ^ a := calc
              q₂ ≤ 123 := by omega
              _ ≤ 4 * 3 ^ 18 := by norm_num
              _ ≤ 4 * 3 ^ a := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) ha18)
            have h1 := blocks_pair_eq_one (M := 4) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
            omega
          · have hlo : 7 ≤ q₂ := by
              by_contra h; have hqe : q₂ = 6 := by omega
              subst hqe; norm_num at hq₂
            have hhi_top : q₂ ≤ 73 := by
              have : q₂ ≤ 74 := by omega
              by_contra h; interval_cases q₂; norm_num at hq₂
            have hub : finsetBlocks 4 (5 ^ a * q₂ ^ a).divisors ≤ 25 := by
              by_cases hhi : q₂ ≤ 19
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha18 hodd 1 1 2 1 (by norm_num)
              have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              by_cases hhi : q₂ ≤ 23
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha18 hodd 5 3 2 1 (by norm_num)
              have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              by_cases hhi : q₂ ≤ 53
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha18 hodd 2 1 5 2 (by norm_num)
              have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              exact
                ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi_top ha18 hodd 2 1 3 1 (by norm_num)
            omega
          · have hq52 : q₂ ≤ 52 := by
              have : q₂ ≠ 53 := fun h => by subst h; norm_num at hlt_v
              omega
            by_cases h47 : q₂ = 47
            · subst h47
              have hlb := lb_int1 (M := 4) (G := 17) hq₁ hq₂ (le_refl 47) (le_refl 47)
                ha18 2 1 16 16 1 (by norm_num [Finset.sum_range_succ])
                (by
                  intro i hi; have _ : i < 2 := by omega
                  interval_cases i <;> norm_num)
              omega
            have hhi43 : q₂ ≤ 43 := by
              by_cases h48 : 48 ≤ q₂
              · exfalso; interval_cases q₂ <;> norm_num at hq₂
              · have : q₂ ≤ 46 := by omega
                by_contra h; interval_cases q₂ <;> norm_num at hq₂
            have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
            have hhi_top : q₂ ≤ 43 := hhi43
            have hub : finsetBlocks 4 (7 ^ a * q₂ ^ a).divisors ≤ 25 := by
              by_cases hhi : q₂ ≤ 17
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha18 hodd 1 1 3 2 (by norm_num)
              have hlo : 19 ≤ q₂ := by
                by_contra h; have hqe : q₂ = 18 := by omega
                subst hqe; norm_num at hq₂
              by_cases hhi : q₂ ≤ 37
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha18 hodd 3 2 2 1 (by norm_num)
              have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              exact
                ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi_top ha18 hodd 9 5 2 1 (by norm_num)
            omega
        · have hM8 : 8 ≤ 2 ^ (e + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          have h2le : q₂ ≤ 8 * q₁ ^ a := calc
            q₂ ≤ 371 := by nlinarith
            _ ≤ 8 * 3 ^ 18 := by norm_num
            _ ≤ 8 * q₁ ^ a := Nat.mul_le_mul_left 8
              (le_trans (Nat.pow_le_pow_left h3 18) (Nat.pow_le_pow_right hq₁.pos ha18))
          have h8 := blocks_pair_eq_one (M := 8) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
          have := finsetBlocks_anti hM8 (q₁ ^ a * q₂ ^ a).divisors
          omega
  exact ⟨hT_eq, ⟨371 ^ a, by rw [hT_eq, two_mul]⟩, hodd_eq⟩

/-- **Exact column-55 prime-square formula.** For every prime `p ≥ 29`,
`T(p^2, 55) = 2 * 329^(p - 1) = 2 * 7^(p - 1) * 47^(p - 1)` (even), and for every prime `p ≥ 31`,
`oddT(p^2, 55) = 695^(p - 1) = 5^(p - 1) * 139^(p - 1)`. -/
theorem col55_prime_square_exact :
    (∀ p : ℕ, p.Prime → 29 ≤ p →
      T (p ^ 2) 55 = 2 * 329 ^ (p - 1) ∧ Even (T (p ^ 2) 55)) ∧
    (∀ p : ℕ, p.Prime → 31 ≤ p → oddT (p ^ 2) 55 = 695 ^ (p - 1)) := by
  have hodd55 : ∀ p : ℕ, p.Prime → 31 ≤ p → oddT (p ^ 2) 55 = 695 ^ (p - 1) := by
    intro p hp hp31
    set a := p - 1 with ha_def
    have ha30 : 30 ≤ a := by omega
    have hodd : Odd (a + 1) := by
      rw [show a + 1 = p by omega]; exact hp.odd_of_ne_two (by omega)
    have hblk : finsetBlocks 2 (5 ^ a * 139 ^ a).divisors = 55 :=
      blocks_pair_exact_e1 (by norm_num) (by norm_num) hodd 3 8 (by omega) (by norm_num)
    have hmem : 695 ^ a ∈ oddTSet (p ^ 2) 55 := by
      have h := odd_pair_mk (q₁ := 5) (q₂ := 139) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [show 5 * 139 = 695 by norm_num, hblk] at h
    rw [oddT_eq_iff hmem]
    rintro w ⟨hw_odd, hw_n, hw_k⟩
    rw [oddDivisorCount_odd hw_odd] at hw_n
    rw [twoDenseBlocks_eq_finsetBlocks] at hw_k
    rcases odd_divisors_card_eq_prime_sq hw_odd hp hw_n with
      ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
    · exact absurd hw_k (prime_sq_prime_pow_blocks_ne (by omega) hqp (by omega) (by nlinarith))
    · rw [← ha_def] at hw_k ⊢
      rw [← mul_pow]
      by_contra hlt_w
      have hP : q₁ * q₂ < 695 := by
        by_contra hge; exact hlt_w (Nat.pow_le_pow_left (by omega) a)
      have hwn : ¬ (q₁ = 5 ∧ q₂ = 139) := fun ⟨h1, h2⟩ => by subst h1; subst h2; omega
      have hgt25 : 27 ≤ finsetBlocks 2 (q₁ ^ a * q₂ ^ a).divisors := by omega
      have h23 : q₁ ≤ 23 := by
        by_contra hgt
        have : 29 ≤ q₁ := by by_contra h; interval_cases q₁ <;> norm_num at hq₁
        nlinarith
      have hq_in : (q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7) ∨
          (q₁ = 11 ∨ q₁ = 13 ∨ q₁ = 17 ∨ q₁ = 19 ∨ q₁ = 23) := by
        interval_cases q₁ <;> norm_num at *
      rcases hq_in with h1 | h2
      · exact odd55_table_3_7 hq₁ hq₂ h1 hlt hP.le ha30 hodd hwn hgt25 hw_k
      · exact odd55_table_11_23 hq₁ hq₂ h2 hlt hP.le ha30 hodd hgt25 hw_k
  refine ⟨fun p hp hp29 => ?_, hodd55⟩
  set a := p - 1 with ha_def
  have ha28 : 28 ≤ a := by omega
  have hodd : Odd (a + 1) := by
    rw [show a + 1 = p by omega]; exact hp.odd_of_ne_two (by omega)
  have hT_eq : T (p ^ 2) 55 = 2 * 329 ^ a := by
    have hblk : finsetBlocks 4 (7 ^ a * 47 ^ a).divisors = 55 :=
      blocks_pair_exact_e2 (by norm_num) (by norm_num) hodd 2 13 (by omega) (by norm_num)
    have hmem : 2 * 329 ^ a ∈ TSet (p ^ 2) 55 := by
      have h := even_pair_mk (e := 1) (q₁ := 7) (q₂ := 47) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hp
      rwa [pow_one, show 7 * 47 = 329 by norm_num,
        show 2 ^ (1 + 1) = 4 by norm_num, hblk] at h
    rw [T_eq_iff hmem]
    rintro v ⟨hv_pos, hv_n, hv_k⟩
    obtain ⟨e, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hv_pos
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · simp only [pow_zero, one_mul] at hv_n hv_k ⊢
      by_cases hp31 : 31 ≤ p
      · have hle_odd : 695 ^ a ≤ m := by
          rw [← hodd55 p hp hp31]; exact Nat.sInf_le ⟨hm_odd, hv_n, hv_k⟩
        have h2_lt : 2 * 329 ^ a < 695 ^ a := by
          have h1 : 2 < 2 ^ a := by
            simpa using (Nat.pow_lt_pow_right (by omega) (show 1 < a by omega) : 2 ^ 1 < 2 ^ a)
          calc 2 * 329 ^ a < 2 ^ a * 329 ^ a := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 658 ^ a := by rw [← mul_pow]; norm_num
            _ ≤ 695 ^ a := Nat.pow_le_pow_left (by norm_num) a
        omega
      · have hp30 : p ≠ 30 := fun h => by subst h; norm_num at hp
        have hp_eq : p = 29 := by omega
        rw [oddDivisorCount_odd hm_odd] at hv_n
        rw [twoDenseBlocks_eq_finsetBlocks] at hv_k
        rcases odd_divisors_card_eq_prime_sq hm_odd hp hv_n with
          ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
        · exact absurd hv_k
            (prime_sq_prime_pow_blocks_ne (by omega) hqp (by omega) (by nlinarith))
        · by_contra hlt_m
          rw [← ha_def, ← mul_pow] at hlt_m
          rw [← ha_def] at hv_k
          have ha_eq : a = 28 := by omega
          have hP : q₁ * q₂ ≤ 337 := by
            by_contra hgt
            have : 2 * 329 ^ 28 < 338 ^ 28 := by norm_num
            have : 338 ^ 28 ≤ (q₁ * q₂) ^ 28 := Nat.pow_le_pow_left (by omega) 28
            rw [ha_eq] at hlt_m; omega
          have h17 : q₁ ≤ 17 := by
            by_contra hgt
            have : 19 ≤ q₁ := by by_contra h; interval_cases q₁; norm_num at hq₁
            nlinarith
          have hq_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13 ∨ q₁ = 17 := by
            interval_cases q₁ <;> norm_num at *
          exact odd55_p29_table hq₁ hq₂ hq_in hlt hP ha28 hodd (by omega) hv_k
    · rw [oddDivisorCount_two_pow_mul e hm_odd] at hv_n
      rw [twoDenseBlocks_two_pow_mul e hm_odd] at hv_k
      rcases odd_divisors_card_eq_prime_sq hm_odd hp hv_n with
        ⟨q, hqp, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, h3, hlt, rfl⟩
      · exfalso
        refine prime_sq_prime_pow_blocks_ne (M := 2 ^ (e + 1)) ?_ hqp (by omega)
          (by nlinarith) hv_k
        exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      · by_contra hlt_v
        rw [← ha_def, ← mul_pow] at hlt_v
        rw [← ha_def] at hv_k
        have h2e : 2 ≤ 2 ^ e := by simpa using Nat.pow_le_pow_right (by omega) he1
        have hP : q₁ * q₂ ≤ 329 := by
          by_contra hgt
          have : 329 ^ a < (q₁ * q₂) ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
          have : 2 * 329 ^ a < 2 ^ e * (q₁ * q₂) ^ a :=
            Nat.mul_lt_mul_of_le_of_lt h2e this (by positivity)
          omega
        have h4_ge : 55 ≤ finsetBlocks 4 (q₁ ^ a * q₂ ^ a).divisors := by
          rw [← hv_k]
          exact finsetBlocks_anti
            (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))) _
        have hq7 : q₁ ≤ 7 := by
          rcases even27_ge29_classify hq₁ hq₂ h3 hlt (by omega) (by omega) hodd (by omega) with
            h7 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h7
          · omega
          · have hub := ub_int (M := 4) (G := 14) hq₁ hq₂ (le_refl 19) (le_refl 19)
              ha28 hodd 1 1 15 14 (by norm_num)
            omega
          · omega
        rcases eq_or_lt_of_le (show 1 ≤ e by omega) with rfl | he2
        · simp only [pow_one, show 2 ^ (1 + 1) = 4 by norm_num] at hv_k hlt_v
          have hq_in : q₁ = 3 ∨ q₁ = 5 ∨ q₁ = 7 := by
            interval_cases q₁ <;> norm_num at *
          rcases hq_in with rfl | rfl | rfl
          · have h2le : q₂ ≤ 4 * 3 ^ a := calc
              q₂ ≤ 109 := by omega
              _ ≤ 4 * 3 ^ 28 := by norm_num
              _ ≤ 4 * 3 ^ a := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) ha28)
            have h1 := blocks_pair_eq_one (M := 4) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
            omega
          · have hlo : 7 ≤ q₂ := by
              by_contra h; have hqe : q₂ = 6 := by omega
              subst hqe; norm_num at hq₂
            have hhi_top : q₂ ≤ 61 := by
              have : q₂ ≤ 65 := by omega
              by_contra h; interval_cases q₂ <;> norm_num at hq₂
            have hub : finsetBlocks 4 (5 ^ a * q₂ ^ a).divisors ≤ 25 := by
              by_cases hhi : q₂ ≤ 19
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha28 hodd 1 1 2 1 (by norm_num)
              have hlo : 23 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              by_cases hhi : q₂ ≤ 23
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha28 hodd 5 3 2 1 (by norm_num)
              have hlo : 29 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              by_cases hhi : q₂ ≤ 53
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha28 hodd 2 1 5 2 (by norm_num)
              have hlo : 59 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              exact
                ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi_top ha28 hodd 2 1 3 1 (by norm_num)
            omega
          · have hhi43 : q₂ ≤ 43 := by
              have : q₂ ≤ 46 := by
                have : q₂ ≠ 47 := fun h => by subst h; norm_num at hlt_v
                omega
              by_contra h; interval_cases q₂ <;> norm_num at hq₂
            have hlo : 11 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
            have hhi_top : q₂ ≤ 43 := hhi43
            have hub : finsetBlocks 4 (7 ^ a * q₂ ^ a).divisors ≤ 25 := by
              by_cases hhi : q₂ ≤ 17
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha28 hodd 1 1 3 2 (by norm_num)
              have hlo : 19 ≤ q₂ := by
                by_contra h; have hqe : q₂ = 18 := by omega
                subst hqe; norm_num at hq₂
              by_cases hhi : q₂ ≤ 37
              · exact
                  ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi ha28 hodd 3 2 2 1 (by norm_num)
              have hlo : 41 ≤ q₂ := by by_contra h; interval_cases q₂ <;> norm_num at hq₂
              exact
                ub_int (M := 4) (G := 12) hq₁ hq₂ hlo hhi_top ha28 hodd 9 5 2 1 (by norm_num)
            omega
        · have hM8 : 8 ≤ 2 ^ (e + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          have h2le : q₂ ≤ 8 * q₁ ^ a := calc
            q₂ ≤ 329 := by nlinarith
            _ ≤ 8 * 3 ^ 28 := by norm_num
            _ ≤ 8 * q₁ ^ a := Nat.mul_le_mul_left 8
              (le_trans (Nat.pow_le_pow_left h3 28) (Nat.pow_le_pow_right hq₁.pos ha28))
          have h8 := blocks_pair_eq_one (M := 8) (by omega) hq₁ hq₂ hlt.ne (by omega) h2le
          have := finsetBlocks_anti hM8 (q₁ ^ a * q₂ ^ a).divisors
          omega
  exact ⟨hT_eq, ⟨329 ^ a, by rw [hT_eq, two_mul]⟩⟩

/-- **Unconditional refutation of Hoft's Conjecture (1) (OEIS A400412).**
It is false that for all `3 ≤ k ≤ n` with `T(n, k) > 0`, `T(n, k)` is odd: at `n = 17^2 = 289`
and `k = 27`, `T(289, 27) = 2 * 1133^16 > 0` is even (and likewise infinitely often across
`n = p^2` in columns `k = 27, 33, 55`). -/
theorem hoft_conjecture_one_false :
    ¬ ∀ n k : ℕ, 3 ≤ k → k ≤ n → 0 < T n k → Odd (T n k) := by
  intro hconj
  obtain ⟨hTeq, hev, _⟩ := col27_prime_square_exact 17 (by norm_num) (by norm_num)
  have hpos : 0 < T (17 ^ 2) 27 := by rw [hTeq]; positivity
  have hodd : Odd (T (17 ^ 2) 27) := hconj (17 ^ 2) 27 (by norm_num) (by norm_num) hpos
  exact (Nat.not_even_iff_odd.mpr hodd) hev

end OeisA400412

end
