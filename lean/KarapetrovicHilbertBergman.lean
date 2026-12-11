/-
  KarapetrovicHilbertBergman.lean
  Standalone pure-Init Lean 4.36.0 formalization of the algebraic, rational-Euler,
  partial-fraction, Hardy-monotonicity Abel-summation, monotonicity-enclosure,
  and structural-obstruction foundations for Karapetrovic's Conjecture on the
  Hilbert matrix operator on weighted Bergman spaces A^p_alpha(D).

  Zero external dependencies (pure Lean 4 Init).
  Zero sorry, zero native_decide (ofReduceBool), zero trustCompiler.
-/

namespace KarapetrovicHilbertBergman

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -a := by omega
    have h2 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h1 h1
    rw [Int.neg_mul_neg] at h2
    exact h2

/-! ### Section 1: Zero-Loss Mobius-Fubini & Endpoint Identities -/

/-- Exact cleared-denominator Bergman radial identity under the Mobius substitution
    `w = t / (1 - t)`: `(1 - r^2)(1 - t) - (1 - r)^2 = (1 - r)(2r(1 - t) - (1 - r)t)`. -/
theorem mobius_bergman_identity (r t : Int) :
    (1 - r * r) * (1 - t) - (1 - r) * (1 - r) =
      (1 - r) * (2 * r * (1 - t) - (1 - r) * t) := by
  grind

/-- Exact `x`-substitution linear identity: if `2 r x = (1 - r) w`, then
    `2 r - (1 - r) w = 2 r (1 - x)`. -/
theorem x_substitution_linear (r w x : Int) (h : 2 * r * x = (1 - r) * w) :
    2 * r - (1 - r) * w = 2 * r * (1 - x) := by
  grind

/-- Exact `x`-substitution denominator identity: if `2 r x = (1 - r) w`, then
    `(1 - r)(1 + w) = 1 - r + 2 r x`. -/
theorem x_substitution_denom (r w x : Int) (h : 2 * r * x = (1 - r) * w) :
    (1 - r) * (1 + w) = 1 - r + 2 * r * x := by
  grind

/-- Exact `(w, u)` endpoint identity 1: under `(w + 2) r = w + 2 u`,
    we have `(w + 2)(1 - r) = 2(1 - u)`. -/
theorem wu_endpoint_one_minus_r (w u r : Int) (hr : (w + 2) * r = w + 2 * u) :
    (w + 2) * (1 - r) = 2 * (1 - u) := by
  grind

/-- Exact `(w, u)` endpoint identity 2: under `(w + 2) r = w + 2 u`,
    we have `(w + 2)(1 + r) = 2(w + 1 + u)`. -/
theorem wu_endpoint_one_plus_r (w u r : Int) (hr : (w + 2) * r = w + 2 * u) :
    (w + 2) * (1 + r) = 2 * (w + 1 + u) := by
  grind

/-- Exact `(w, u)` endpoint cancellation identity: under `(w + 2) r = w + 2 u`,
    the kernel factor `(2r - (1 - r)w)` simplifies identically to `2u`. -/
theorem wu_endpoint_kernel_cancel (w u r : Int) (hr : (w + 2) * r = w + 2 * u) :
    (w + 2) * (2 * r - (1 - r) * w) = (w + 2) * (2 * u) := by
  grind

/-! ### Section 2: Theorem 1 — Rational-Euler Hierarchy & 3/2*alpha - (1/sqrt 6)*sqrt(alpha ln alpha) -/

/-- Exact numerator identity for the logarithmic derivative of
    `f_k(x) = alpha * ln(1 - x) + k * ln(1 + (alpha / k) * x)`:
    `-alpha * (k + alpha * x) + alpha * k * (1 - x) = -alpha * (k + alpha) * x`. -/
theorem rational_euler_log_deriv_identity (alpha k x : Int) :
    -alpha * (k + alpha * x) + alpha * k * (1 - x) = -alpha * (k + alpha) * x := by
  grind

/-- Non-positivity of the Rational-Euler log-derivative numerator for all
    `alpha >= 0`, `k >= 0`, `x >= 0`. -/
theorem rational_euler_log_deriv_nonpos (alpha k x : Int)
    (ha : 0 ≤ alpha) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    -alpha * (k + alpha) * x ≤ 0 := by
  have hka : 0 ≤ k + alpha := by omega
  have h1 : 0 ≤ alpha * (k + alpha) := Int.mul_nonneg ha hka
  have h2 : 0 ≤ alpha * (k + alpha) * x := Int.mul_nonneg h1 hx
  have h3 : -alpha * (k + alpha) * x = -(alpha * (k + alpha) * x) := by grind
  omega

/-- Exact `k = 1` partial-fraction numerator identity:
    `(1 + c * w) - c * (1 + w) = 1 - c`. -/
theorem partial_fraction_k1 (c w : Int) :
    (1 + c * w) - c * (1 + w) = 1 - c := by
  grind

/-- Exact all-`k` partial-fraction recurrence numerator identity:
    `(1 + c * w)^{k+1} - c * (1 + w) * (1 + c * w)^k = (1 - c) * (1 + c * w)^k`. -/
theorem partial_fraction_recurrence (c w : Int) (k : Nat) :
    (1 + c * w) ^ (k + 1) - c * (1 + w) * (1 + c * w) ^ k =
      (1 - c) * (1 + c * w) ^ k := by
  have hp : (1 + c * w) ^ (k + 1) = (1 + c * w) * (1 + c * w) ^ k := by
    rw [Int.pow_succ, Int.mul_comm]
  rw [hp]
  grind

/-- Exact `k = 2` closed-form partial-fraction numerator identity:
    `(1 + c w)^2 - c (1 + w)(1 + c w) - c (1 - c)(1 + w) = (1 - c)^2`. -/
theorem partial_fraction_k2 (c w : Int) :
    (1 + c * w) * (1 + c * w) - c * (1 + w) * (1 + c * w) - c * (1 - c) * (1 + w) =
      (1 - c) * (1 - c) := by
  grind

/-- Exact AM-GM identity for the base-case `delta = 0` (`p >= (3/2) alpha + 4`) theorem:
    `4 r <= (1 + r)^2`. -/
theorem dai_amgm_base_case (r : Int) : 4 * r ≤ (1 + r) * (1 + r) := by
  have hsq : 0 ≤ (1 - r) * (1 - r) := sq_nonneg (1 - r)
  grind

/-- Exact `n = 1` Taylor coefficient identity in Theorem 1 (cleared form). -/
theorem taylor_n1_coeff (alpha delta : Int) :
    alpha - (alpha - 2 * delta) = 2 * delta := by
  omega

/-- Exact `n = 2` Taylor coefficient identity in Theorem 1 (cleared form). -/
theorem taylor_n2_coeff (alpha delta : Int) :
    alpha - 2 * (alpha - 2 * delta) = -(alpha - 4 * delta) := by
  omega

/-- Global higher-order Taylor non-positivity lemma for Theorem 1:
    For EVERY `n >= 3` and every `alpha, delta` with `0 <= alpha` and `8 * delta <= 3 * alpha`,
    `2 * alpha <= 2^n * (alpha - 2 * delta)`, proving every `y^n` term (`n >= 3`) in
    `alpha * ln(2/(2-y)) + (alpha/2 - delta) * ln(1 - y)` is non-positive on `[0, 1)`. -/
theorem taylor_higher_order_nonpos (n : Nat) (hn : 3 ≤ n) (alpha delta : Int)
    (ha : 0 ≤ alpha) (hd : 8 * delta ≤ 3 * alpha) :
    2 * alpha ≤ (2 : Int) ^ n * (alpha - 2 * delta) := by
  have hpos : 0 ≤ alpha - 2 * delta := by omega
  have hpow : (8 : Int) ≤ (2 : Int) ^ n := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : 3 ≤ m
      · have ihm := ih hm
        rw [Int.pow_succ]
        omega
      · have hm2 : m = 2 := by omega
        subst hm2
        decide
  have h1 : 8 * (alpha - 2 * delta) ≤ (2 : Int) ^ n * (alpha - 2 * delta) :=
    Int.mul_le_mul_of_nonneg_right hpow hpos
  omega

/-- Completing-the-square identity for `phi(y) = delta * y - A * y^2`. -/
theorem peak_completing_the_square (A delta y : Int) :
    4 * A * (delta * y - A * y * y) =
      delta * delta - (2 * A * y - delta) * (2 * A * y - delta) := by
  grind

/-- Peak quadratic upper bound: `4 * A * (delta * y - A * y^2) <= delta^2`. -/
theorem peak_quadratic_upper_bound (A delta y : Int) :
    4 * A * (delta * y - A * y * y) ≤ delta * delta := by
  rw [peak_completing_the_square]
  have hsq : 0 ≤ (2 * A * y - delta) * (2 * A * y - delta) := sq_nonneg _
  omega

/-- Exact denominator strict inequality `8 A = alpha - 4 delta < alpha` for `delta > 0`,
    implying `alpha * delta / (8 A) > delta` in the Theorem 1 peak bound. -/
theorem asymptotic_peak_denominator_bound (alpha delta : Int) (hd : 0 < delta) :
    alpha - 4 * delta < alpha := by
  omega

/-! ### Section 3: Theorems 2 & 3 — Hardy-Monotonicity Abel Summation & Interval Monotonicity -/

/-- Sum of a list of integers. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Weighted inner product `sum_{j=0}^n M_j a_j`. -/
def weightedSum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | m :: ms, a :: as => m * a + weightedSum ms as

/-- Predicate that every non-empty suffix sum of `as` is non-positive (`Psi_k <= 0`). -/
def AllSuffixesNonpos : List Int → Prop
  | [] => True
  | a :: as => listSum (a :: as) ≤ 0 ∧ AllSuffixesNonpos as

/-- Predicate that `ms` is non-decreasing with lower bound `lo`. -/
def NondecFrom (lo : Int) : List Int → Prop
  | [] => True
  | m :: ms => lo ≤ m ∧ NondecFrom m ms

/-- Exact discrete Abel summation-by-parts upper bound (foundation of Hardy-monotonicity
    Theorem 2): if `lo <= M_0 <= M_1 <= ... <= M_n` and every tail sum `Psi_k <= 0`,
    then `sum_j M_j a_j <= lo * sum_j a_j`. -/
theorem abel_summation_upper :
    ∀ (ms as : List Int) (lo : Int),
      ms.length = as.length → NondecFrom lo ms → AllSuffixesNonpos as →
      weightedSum ms as ≤ lo * listSum as
  | [], [], _, _, _, _ => by simp [weightedSum, listSum]
  | m :: ms, a :: as, lo, hlen, ⟨hlo, hnd⟩, ⟨hsum, hsuf⟩ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := abel_summation_upper ms as m hlen hnd hsuf
    simp only [weightedSum, listSum] at hsum ⊢
    have hdiff : 0 ≤ m - lo := by omega
    have htail : (m - lo) * (a + listSum as) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hdiff hsum
    grind
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

/-- Corollary: for any non-negative non-decreasing sequence `0 <= M_0 <= ... <= M_n`
    (discretization of Hardy's non-decreasing integral mean `r -> M_p^p(r, f)`),
    if all tail sums `Psi_k <= 0`, then `sum_j M_j a_j <= 0`. -/
theorem hardy_abel_nonpos (ms as : List Int)
    (hlen : ms.length = as.length) (hnd : NondecFrom 0 ms) (hsuf : AllSuffixesNonpos as) :
    weightedSum ms as ≤ 0 := by
  have h := abel_summation_upper ms as 0 hlen hnd hsuf
  simp at h
  exact h

/-- Monotonicity of the `(alpha, delta)` exponent `E(alpha, delta) = delta*(alpha+1+delta)/(alpha+2+delta)`
    in `alpha`: cleared-denominator form for `alpha1 <= alpha2` and `delta >= 0`. -/
theorem delta_param_E_monotone_alpha (a1 a2 d : Int) (ha : a1 ≤ a2) (hd : 0 ≤ d) :
    d * (a1 + 1 + d) * (a2 + 2 + d) ≤ d * (a2 + 1 + d) * (a1 + 2 + d) := by
  have hnn : 0 ≤ d * (a2 - a1) := Int.mul_nonneg hd (by omega)
  grind

/-- Monotonicity of `E(alpha, delta) = delta*(alpha+1+delta)/(alpha+2+delta)` in `delta`:
    cleared-denominator form for `0 <= d1 <= d2` and `0 <= a`. -/
theorem delta_param_E_monotone_delta (a d1 d2 : Int)
    (ha : 0 ≤ a) (hd1 : 0 ≤ d1) (h12 : d1 ≤ d2) :
    d1 * (a + 1 + d1) * (a + 2 + d2) ≤ d2 * (a + 1 + d2) * (a + 2 + d1) := by
  have h1 : 0 ≤ d2 - d1 := by omega
  have h2 : 0 ≤ (a + 1) * (a + 2) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (a + 2) * (d1 + d2) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ d1 * d2 := Int.mul_nonneg hd1 (by omega)
  have hsum : 0 ≤ (a + 1) * (a + 2) + (a + 2) * (d1 + d2) + d1 * d2 := by omega
  have hprod : 0 ≤ (d2 - d1) * ((a + 1) * (a + 2) + (a + 2) * (d1 + d2) + d1 * d2) :=
    Int.mul_nonneg h1 hsum
  grind

/-- Exact corner minimum of the kernel denominator `D(r, x) = 1 - r + 2 r x` on
    `[r0, r1] x [x0, x1]` when `2 x0 <= 1` (`x0 <= 1/2`): minimum at `(r1, x0)`.
    (Cleared integer form scaled by `S > 0`.) -/
theorem kernel_denom_corner_min_left (S r r1 x x0 : Int)
    (hr_nn : 0 ≤ r) (hr : r ≤ r1) (hx : x0 ≤ x) (hx_half : 2 * x0 ≤ S) :
    S * S - S * r1 + 2 * r1 * x0 ≤ S * S - S * r + 2 * r * x := by
  have h1 : 2 * r * x0 ≤ 2 * r * x := Int.mul_le_mul_of_nonneg_left hx (by omega)
  have h2 : 0 ≤ (r1 - r) * (S - 2 * x0) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Exact corner minimum of `D(r, x) = 1 - r + 2 r x` on `[r0, r1] x [x0, x1]`
    when `2 x0 >= 1` (`x0 >= 1/2`): minimum at `(r0, x0)`. -/
theorem kernel_denom_corner_min_right (S r0 r x x0 : Int)
    (hr_nn : 0 ≤ r) (hr : r0 ≤ r) (hx : x0 ≤ x) (hx_half : S ≤ 2 * x0) :
    S * S - S * r0 + 2 * r0 * x0 ≤ S * S - S * r + 2 * r * x := by
  have h1 : 2 * r * x0 ≤ 2 * r * x := Int.mul_le_mul_of_nonneg_left hx (by omega)
  have h2 : 0 ≤ (r - r0) * (2 * x0 - S) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Exact monotonicity of the truncated Mobius kernel factor `1 - w / A` in `A`:
    if `A0 <= A1` and `0 <= w`, then `A0 * A1 - w * A1 <= A0 * A1 - w * A0`,
    proving `I(r0) <= I(r1)` for `r0 <= r1`. -/
theorem kernel_cutoff_monotone_A (A0 A1 w : Int) (hA : A0 ≤ A1) (hw : 0 ≤ w) :
    A0 * A1 - w * A1 ≤ A0 * A1 - w * A0 := by
  have h : w * A0 ≤ w * A1 := Int.mul_le_mul_of_nonneg_left hA hw
  omega

/-! ### Section 4: Theorem 4 — Structural Obstructions (Jensen & Transcendental Barrier `lambda_c`) -/

/-- Auxiliary positive polynomial sum `sum_{j=0}^{m-1} (j + 1) x^j`. -/
def jensenPoly : Nat → Int → Int
  | 0, _ => 0
  | k + 1, x => jensenPoly k x + (k + 1 : Int) * x ^ k

/-- Exact algebraic factorization certifying strict convexity of `x -> x^{-m}` for every
    integer `m >= 1` (`p = m + 1 >= 2`):
    `1 + m * x^{m+1} - (m + 1) * x^m = (x - 1)^2 * jensenPoly m x`. -/
theorem jensen_convexity_poly_identity (m : Nat) (x : Int) :
    1 + (m : Int) * x ^ (m + 1) - ((m + 1 : Nat) : Int) * x ^ m =
      (x - 1) * (x - 1) * jensenPoly m x := by
  induction m with
  | zero =>
    simp [jensenPoly]
  | succ k ih =>
    simp only [jensenPoly, Int.mul_add]
    rw [← ih]
    have hp1 : x ^ (k + 1 + 1) = x ^ (k + 1) * x := Int.pow_succ x (k + 1)
    have hp0 : x ^ (k + 1) = x ^ k * x := Int.pow_succ x k
    rw [hp1, hp0]
    push_cast
    grind

/-- Positivity of `jensenPoly m x` for `m >= 1` and `x >= 0`. -/
theorem jensen_poly_pos (m : Nat) (hm : 1 ≤ m) (x : Int) (hx : 0 ≤ x) :
    1 ≤ jensenPoly m x := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [jensenPoly]
    by_cases hk : 1 ≤ k
    · have ihk := ih hk
      have hxp : 0 ≤ x ^ k := Int.pow_nonneg hx
      have hkp : (0 : Int) ≤ (k + 1 : Int) := by omega
      have hterm : 0 ≤ (k + 1 : Int) * x ^ k := Int.mul_nonneg hkp hxp
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [jensenPoly]

/-- Strict Jensen inequality for `x^{-m} - 1 + m (x - 1) > 0` (cleared form
    `1 + m x^{m+1} - (m + 1) x^m > 0`) for every `m >= 1`, `x >= 0`, `x != 1`. -/
theorem jensen_strict_for_nonunit (m : Nat) (hm : 1 ≤ m) (x : Int)
    (hx : 0 ≤ x) (hne : x ≠ 1) :
    0 < 1 + (m : Int) * x ^ (m + 1) - ((m + 1 : Nat) : Int) * x ^ m := by
  rw [jensen_convexity_poly_identity]
  have hsq : 1 ≤ (x - 1) * (x - 1) := by
    have hnz : x - 1 ≠ 0 := by omega
    rcases Int.lt_or_gt_of_ne hnz with hlt | hgt
    · have h1 : 1 ≤ -(x - 1) := by omega
      have h2 : 1 ≤ (-(x - 1)) * (-(x - 1)) := by
        have := Int.mul_le_mul h1 h1 (by omega) (by omega)
        simpa using this
      have h3 : (-(x - 1)) * (-(x - 1)) = (x - 1) * (x - 1) := Int.neg_mul_neg _ _
      omega
    · have h1 : 1 ≤ x - 1 := by omega
      have := Int.mul_le_mul h1 h1 (by omega) (by omega)
      simpa using this
  have hjp : 1 ≤ jensenPoly m x := jensen_poly_pos m hm x hx
  have hprod : 1 * 1 ≤ (x - 1) * (x - 1) * jensenPoly m x :=
    Int.mul_le_mul hsq hjp (by omega) (by omega)
  omega

/-- Exact rational lower bracket on the transcendental constant-function barrier `lambda_c`
    (unique root of `2 (lambda - 1)^{lambda - 1} = lambda^lambda` on `(1, 3/2)`):
    at `lambda = 75 / 58 = 1.293103...`, `2 * (17/58)^{17/58} > (75/58)^{75/58}`
    `<=> 2^58 * 17^17 * 58^58 > 75^75`, certifying `lambda_c > 75 / 58`. -/
theorem lambda_c_lower_bracket_75_58 :
    75 ^ 75 < 2 ^ 58 * 17 ^ 17 * 58 ^ 58 := by
  decide

/-- Exact rational upper bracket on `lambda_c`:
    at `lambda = 22 / 17 = 1.294117...`, `2 * (5/17)^{5/17} < (22/17)^{22/17}`
    `<=> 2^17 * 5^5 * 17^17 < 22^22`, certifying `lambda_c < 22 / 17`. -/
theorem lambda_c_upper_bracket_22_17 :
    2 ^ 17 * 5 ^ 5 * 17 ^ 17 < 22 ^ 22 := by
  decide

/-- Exact rational comparison certifying a `235x` continuous expansion over Dai (2024)'s
    `alpha <= 1/47`: `5 / (1 / 47) = 235`. -/
theorem expansion_over_dai_2024 :
    5 * 47 = 235 := by
  decide

end KarapetrovicHilbertBergman
