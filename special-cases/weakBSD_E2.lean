import OMAMW

/-
# The weak Birch and Swinnerton-Dyer conjecture for the elliptic curve y^2 = x^3 - 2x, of rank 1

A checked special case of the catalogue statement WeierstrassCurve.Affine.Rat.weakBSD
(FormalConjectures/Millennium/BSD.lean), produced during the live event of 29-30 November 2026.

Main theorem (end of the file):

  theorem OMACM2.weakBSD_E2 : WeierstrassCurve.Affine.NumberField.WeakBSD OMACM2.E2

where  E2 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -2, 0⟩  is the curve y^2 = x^3 - 2x (conductor 256). Here the
L-function vanishes at s = 1 to order exactly 1 and the group of rational points has rank exactly 1
(OMACM2.finrank_point_E2; the point (-1, 1) has infinite order). The last declaration of the file checks that
the theorem is the instance of the catalogue statement at E2.

Axioms of the main theorem: propext, Classical.choice, Quot.sound.

Imports. The single import OMAMW is a library copy of the merged proof
  proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.lean   (git blob 86006b98cb8ae9d4ade51748b3dcf14fca6f9132)
of the repository lefttosolve2/open-math-agents: the Mordell-Weil theorem over number fields with its 2-descent
map, which that file adapts from M. Stoll's EllipticCurves repository (Apache-2.0). To obtain OMAMW.lean from that
file make two edits: replace its first line (the import of the reduction module) by the two lines
  import FormalConjectures.Millennium.BSD
  import Mathlib
and delete its last theorem (OMA.solution). Compile it once to an object file and put it on the search path:
  lake env lean --root=DIR -o DIR/OMAMW.olean -i DIR/OMAMW.ilean DIR/OMAMW.lean
  LEAN_PATH=$(lake env printenv LEAN_PATH):DIR lean weakBSD_E2.lean
(in the formal-conjectures checkout at the pin of the repository; Lean 4.33.1; about one minute in total).
Nothing else is imported: Mathlib and the catalogue file (for its definitions) come through OMAMW.

Structure of the proof (one namespace or section per part):

  OMAHecke, OMABridge, OMAAE.bridge
              as in weakBSD_E4.lean: the coefficients of the L-function of Mathlib are multiplicative, and at a
              prime p not dividing the discriminant of an integral model W the coefficient is p + 1 - #W(F_p),
              with the Hecke recursion at the powers of p.
  cmB, cmC    from weakBSD_E4.lean: the point counts of y^2 = x^3 - 4x modulo p (used as a reference curve).
  cm2Aa, cm2Ab   rank 1. With the descent map μ of the library (kernel 2 E(ℚ)) and its first component
              x modulo squares: every rational point has x in ±1, ±2 times a square, and a point whose x is a
              nonzero square is twice a rational point (explicit halving). So E(ℚ) / 2 E(ℚ) has order 4, the
              2-torsion has order 2, and the rank is 1 by the Mordell-Weil theorem.
  cm2B        Jacobsthal sums for y^2 = x^3 - 2x: p + 1 - #E2(F_p) = 2 A' with A'^2 + B'^2 = p (p ≡ 1 mod 4),
              and #E2(F_p) = p + 1 (p ≡ 3 mod 4).
  cm2C        a congruence modulo p: (p + 1 - #E2(F_p)) * 2^((p-1)/4) = p + 1 - #E4(F_p) in ZMod p.
  cm2D        the quartic residue character of 2 (Gauss; proof of Dirichlet by Jacobi symbols): for
              p = A^2 + B^2, A ≡ 1 (mod 4), B even, the value of 2^((p-1)/4) modulo p according to B mod 8.
  cm2K        hence #E2(F_p) in terms of A and B: p + 1 - #E2(F_p) = cm2Weight A B + cm2Weight A (-B).
  cm2E        the theta coefficients cm2Coeff n = sum over a^2 + b^2 = n, a ≡ 1 (mod 4), b even, of the real
              part of i^(b/2) (a + b i): multiplicativity and prime powers (Gaussian integers, Hecke character).
  cm2F        the prime 2: the equation is minimal at 2 (discriminant 2^9) with additive reduction.
  cm2G        the theta series sum cm2Coeff n exp(-pi n t / 8) in terms of the HurwitzZeta kernels of Mathlib,
              and its functional equation theta(1/t) = -t^2 theta(t): the sign is -1.
  cm2H        Hecke's argument with sign -1: an entire continuation L with L(1) = 0, and L'(1) ≠ 0 as soon as
              the integral of theta(t) log t over t > 1 is positive; so the order at s = 1 is exactly 1.
  cm2Ia, cm2Ib   that integral is the sum of cm2Coeff n times J(n), J(n) = ∫_1^∞ exp(-pi n t / 8) log t dt,
              and it is positive by an explicit estimate (it is about 1.709; L'(E, 1) is about 1.342).
  cm2J        absolute convergence of the Dirichlet series for Re s > 3/2.
  glue        LFunction_E2_eq : E2.LFunction n = cm2Coeff n for all n, then weakBSD_E2.
-/

/-! Prime power coefficients of the L-function of a Weierstrass curve over the rationals. -/

namespace OMAHecke

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The local polynomial is `1 - a T + c T ^ 2`, with `c` the size of the residue field or `0`. -/
theorem exists_localPolynomial_eq (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · exact ⟨_, _, Or.inl rfl, rfl⟩
  · exact ⟨1, 0, Or.inr rfl, by simp⟩
  · exact ⟨-1, 0, Or.inr rfl, by simp⟩
  · exact ⟨0, 0, Or.inr rfl, by simp⟩

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The recurrence of order two for the coefficients of the local power series. -/
theorem exists_localPowerSeries_recurrence (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.coeff 0 (W.localPowerSeries R) = 1 ∧
    ∃ c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      ∀ k, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff (k + 1) (W.localPowerSeries R)
          - c * PowerSeries.coeff k (W.localPowerSeries R) := by
  obtain ⟨a, c, hc, hP⟩ := exists_localPolynomial_eq R W
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
    rw [← hP]
    unfold WeierstrassCurve.localPowerSeries
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    rw [hP]
    simp
  obtain ⟨h0, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a c _ hmul
  exact ⟨h0, c, hc, fun k ↦ by rw [h1]; exact hrec k⟩

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  haveI : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _

/-- The coefficients of the L-function of a Weierstrass curve over the rationals: the first one
is `1`, they are multiplicative, and the prime powers satisfy a recurrence of order two. -/
theorem LFunction_structure (E : WeierstrassCurve ℚ) :
    E.LFunction 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → E.LFunction (m * n) = E.LFunction m * E.LFunction n) ∧
    ∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k) := by
  have hmult := isMultiplicative_LFunction E
  refine ⟨hmult.map_one, fun m n hmn ↦ hmult.map_mul_of_coprime hmn, fun p hp ↦ ?_⟩
  set P : Nat.Primes := ⟨p, hp⟩ with hP
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P with hv₀
  obtain ⟨-, c, hc, hrec⟩ := exists_localPowerSeries_recurrence (v₀.adicCompletionIntegers ℚ)
    (E.baseChange (v₀.adicCompletion ℚ))
  have hcard : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [card_residueField, hv₀, Equiv.apply_symm_apply]
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E P k
  refine ⟨c, ?_, fun k ↦ ?_⟩
  · rcases hc with hc | hc
    · left
      rw [hc, hcard]
    · exact Or.inr hc
  · have h1 : E.LFunction p = PowerSeries.coeff 1
        ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
      have := hpow 1
      rwa [pow_one] at this
    rw [hpow, hpow, hpow, h1]
    exact hrec k

/-- The coefficient at `p * m`, for a prime `p`. -/
theorem LFunction_prime_mul (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧ ∀ m : ℕ, E.LFunction (p * m) =
      E.LFunction p * E.LFunction m - c * (if p ∣ m then E.LFunction (m / p) else 0) := by
  obtain ⟨-, hmul, hrec⟩ := LFunction_structure E
  obtain ⟨c, hc, hk⟩ := hrec p hp
  refine ⟨c, hc, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hcop : ∀ j, (p ^ j).Coprime m' := fun j ↦
      Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
    rcases e with _ | e
    · rw [pow_zero, one_mul, if_neg hm', mul_zero, sub_zero]
      have h1 := hmul (p ^ 1) m' (hcop 1)
      rwa [pow_one] at h1
    · have hdvd : p ∣ p ^ (e + 1) * m' :=
        Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero e)) m'
      have hdiv : p ^ (e + 1) * m' / p = p ^ e * m' := by
        rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
      have hpm : p * (p ^ (e + 1) * m') = p ^ (e + 2) * m' := by
        rw [← mul_assoc, ← pow_succ']
      rw [if_pos hdvd, hdiv, hpm, hmul _ _ (hcop (e + 2)), hmul _ _ (hcop (e + 1)),
        hmul _ _ (hcop e), hk e]
      ring

/-- `f` is a combination of the functions `n ↦ a (n / d)` on the multiples of `d`, for the
divisors `d` of `g`. -/
def Rep (a : ℕ → ℤ) (g : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℤ, ∀ n, f n = ∑ d ∈ g.divisors, if d ∣ n then c d * a (n / d) else 0

theorem rep_one (a : ℕ → ℤ) : Rep a 1 a :=
  ⟨fun _ ↦ 1, fun n ↦ by simp⟩

theorem Rep.comb {a : ℕ → ℤ} {g : ℕ} {f₁ f₂ : ℕ → ℤ} (h₁ : Rep a g f₁) (h₂ : Rep a g f₂)
    (x y : ℤ) : Rep a g (fun n ↦ x * f₁ n + y * f₂ n) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨fun d ↦ x * c₁ d + y * c₂ d, fun n ↦ ?_⟩
  beta_reduce
  rw [hc₁ n, hc₂ n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

theorem Rep.mono {a : ℕ → ℤ} {g g' : ℕ} {f : ℕ → ℤ} (h : Rep a g f) (hg : g ∣ g')
    (hg' : g' ≠ 0) : Rep a g' f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun d ↦ if d ∣ g then c d else 0, fun n ↦ ?_⟩
  beta_reduce
  rw [hc n, ← Finset.sum_subset (Nat.divisors_subset_of_dvd hg' hg)]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [if_pos (Nat.dvd_of_mem_divisors hd)]
  · intro d _ hd
    have hdg : ¬ d ∣ g := fun hdg ↦
      hd (Nat.mem_divisors.mpr ⟨hdg, ne_zero_of_dvd_ne_zero hg' hg⟩)
    rw [if_neg hdg, zero_mul, ite_self]

theorem Rep.shift {a : ℕ → ℤ} {g : ℕ} {f : ℕ → ℤ} (h : Rep a g f) {p : ℕ} (hp : 0 < p)
    (hg : g ≠ 0) : Rep a (p * g) (fun n ↦ if p ∣ n then f (n / p) else 0) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e ↦ if p ∣ e ∧ e / p ∣ g then c (e / p) else 0, fun n ↦ ?_⟩
  beta_reduce
  have himg : g.divisors.image (fun d ↦ p * d) ⊆ (p * g).divisors := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd), Nat.mul_ne_zero hp.ne' hg⟩
  rw [← Finset.sum_subset himg,
    Finset.sum_image (fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left hp hxy)]
  · by_cases hpn : p ∣ n
    · rw [if_pos hpn, hc (n / p)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
      have h1 : p * d / p = d := Nat.mul_div_cancel_left d hp
      have h2 : d ∣ n / p ↔ p * d ∣ n := Nat.dvd_div_iff_mul_dvd hpn
      have h3 : n / p / d = n / (p * d) := Nat.div_div_eq_div_mul n p d
      rw [h1, if_pos (show p ∣ p * d ∧ d ∣ g from ⟨Dvd.intro d rfl, hdg⟩), h3]
      by_cases hd' : d ∣ n / p
      · rw [if_pos hd', if_pos (h2.mp hd')]
      · rw [if_neg hd', if_neg (fun hx ↦ hd' (h2.mpr hx))]
    · rw [if_neg hpn]
      symm
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [if_neg (fun hdvd ↦ hpn (dvd_trans (Dvd.intro d rfl) hdvd))]
  · intro e _ hnot
    have hcond : ¬ (p ∣ e ∧ e / p ∣ g) := by
      rintro ⟨hpe, heg⟩
      exact hnot (Finset.mem_image.mpr
        ⟨e / p, Nat.mem_divisors.mpr ⟨heg, hg⟩, Nat.mul_div_cancel' hpe⟩)
    rw [if_neg hcond, zero_mul, ite_self]

/-- From `p * m` to `p ^ e * m`. -/
theorem prime_pow_mul (a : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    (h : ∃ A C : ℤ, ∀ m, a (p * m) = A * a m - C * (if p ∣ m then a (m / p) else 0)) (e : ℕ) :
    ∃ α β : ℤ, ∀ n, a (p ^ e * n) = α * a n - β * (if p ∣ n then a (n / p) else 0) := by
  obtain ⟨A, C, hAC⟩ := h
  induction e with
  | zero => exact ⟨1, 0, fun n ↦ by simp⟩
  | succ e ih =>
    obtain ⟨α, β, hαβ⟩ := ih
    refine ⟨α * A - β, α * C, fun n ↦ ?_⟩
    have h1 : p ^ (e + 1) * n = p ^ e * (p * n) := by rw [pow_succ, mul_assoc]
    rw [h1, hαβ (p * n), if_pos (Dvd.intro n rfl), Nat.mul_div_cancel_left n hp.pos, hAC n]
    ring

/-- A sequence with a relation for `a (p * m)` at every prime `p` has one for `a (g * n)` at
every `g`. -/
theorem hecke_of_prime (a : ℕ → ℤ)
    (h : ∀ p : ℕ, p.Prime →
      ∃ A C : ℤ, ∀ m, a (p * m) = A * a m - C * (if p ∣ m then a (m / p) else 0)) :
    ∀ g : ℕ, 0 < g → Rep a g (fun n ↦ a (g * n)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    rcases Nat.lt_or_ge 1 g with h1 | h1
    · obtain ⟨p, hp, hpdvd⟩ : ∃ p, p.Prime ∧ p ∣ g :=
        ⟨g.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd g⟩
      obtain ⟨e, g', hg', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg.ne' p hp.ne_one
      have he : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hpdvd
        exact hg' hpdvd
      have hg'pos : 0 < g' := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
      have hlt : g' < p ^ e * g' := by
        calc g' = 1 * g' := (one_mul _).symm
          _ < p ^ e * g' := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he hp.one_lt) hg'pos
      have ih' := ih g' hlt hg'pos
      obtain ⟨α, β, hαβ⟩ := prime_pow_mul a hp (h p hp) e
      have r1 : Rep a (p ^ e * g') (fun n ↦ a (g' * n)) :=
        ih'.mono (Dvd.intro_left _ rfl) hg.ne'
      have r2 : Rep a (p ^ e * g') (fun n ↦ if p ∣ n then a (g' * (n / p)) else 0) :=
        (ih'.shift hp.pos hg'pos.ne').mono (Nat.mul_dvd_mul_right (dvd_pow_self p he) g') hg.ne'
      obtain ⟨c, hc⟩ := r1.comb r2 α (-β)
      refine ⟨c, fun n ↦ ?_⟩
      rw [← hc n]
      beta_reduce
      rw [mul_assoc, hαβ (g' * n)]
      have hiff : p ∣ g' * n ↔ p ∣ n :=
        ⟨fun hd ↦ (hp.dvd_mul.mp hd).resolve_left hg', fun hd ↦ Dvd.dvd.mul_left hd g'⟩
      by_cases hpn : p ∣ n
      · rw [if_pos (hiff.mpr hpn), if_pos hpn, Nat.mul_div_assoc g' hpn]
        ring
      · rw [if_neg (fun hd ↦ hpn (hiff.mp hd)), if_neg hpn]
        ring
    · have hg1 : g = 1 := by omega
      subst hg1
      obtain ⟨c, hc⟩ := rep_one a
      refine ⟨c, fun n ↦ ?_⟩
      beta_reduce
      rw [one_mul]
      exact hc n

/-- The coefficient of the L-function at `g * n`. -/
theorem LFunction_mul (E : WeierstrassCurve ℚ) (g : ℕ) (hg : 0 < g) :
    ∃ c : ℕ → ℤ, ∀ n : ℕ, E.LFunction (g * n) =
      ∑ d ∈ g.divisors, if d ∣ n then c d * E.LFunction (n / d) else 0 := by
  have hprime : ∀ p : ℕ, p.Prime → ∃ A C : ℤ, ∀ m, E.LFunction (p * m) =
      A * E.LFunction m - C * (if p ∣ m then E.LFunction (m / p) else 0) := by
    intro p hp
    obtain ⟨c, -, h⟩ := LFunction_prime_mul E hp
    exact ⟨E.LFunction p, c, h⟩
  exact hecke_of_prime (fun n ↦ E.LFunction n) hprime g hg

end OMAHecke


/-! Good reduction: the local factor of the L-function of an elliptic curve over the rationals
  at a prime not dividing the discriminant of an integral model is given by the point count of
  that model modulo the prime. The helper lemmas are in the namespace OMABridge, the final theorem
  is OMAAE.bridge. -/

namespace OMABridge

section PrimePowers

/-! Prime power coefficients of the L-function. This section is adapted from the file hecke.lean
  of the same project (namespace OMAHecke). -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

/-! Invariance of the reduction under a change of minimal model over a discrete valuation ring.
  The lemmas of this section up to card_point_variableChange_eq are adapted from the first sections
  of the reduction file WeierstrassCurve.Affine.NumberField.weakBSD.R1 of the same repository. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a DVR, an element of the fraction field has valuation `≤ 1` iff it lies in `R`. -/
lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

/-- Over a DVR, an element of `K` has valuation `1` iff it is the image of a unit in `Rˣ`. -/
lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) := hmul.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 := by gcongr
      _ = v (algebraMap R K (u : R)) := mul_one _

/-- The valuation of a sum is the valuation of the dominant term. -/
lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

/-- Silverman Proposition VII.1.3(b): a variable change between two integral Weierstrass
  equations with `v(u) = 1` has `r, s, t ∈ R`. -/
lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt
                        (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

/-- Two minimal Weierstrass equations for an elliptic curve over a DVR differ by a variable change
  with `u ∈ Rˣ` and `r, s, t ∈ R`. -/
lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

/-- Bijection on affine nonsingular points induced by a `VariableChange` over a field. -/
lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    -- (mk 1 x 0 y * C) = ⟨u, 0, s, 0⟩ * (mk 1 (u^2 x + r) 0 (u^3 y + s u^2 x + t))
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

/-- Two minimal Weierstrass equations of the same elliptic curve over a discrete valuation ring:
  good reduction of one is good reduction of the other, and the two reductions have the same
  number of points. This is the good reduction case of the comparison of the local polynomials of
  two minimal models in the reduction file quoted above. -/
lemma goodReduction_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    (W.HasGoodReduction R ↔ (C • W).HasGoodReduction R) ∧
      Nat.card ((C • W).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W)).baseChange K =
      (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr
      ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  exact ⟨hgood, hcard⟩

/-- An integral Weierstrass equation with unit discriminant is minimal, and the valuation of its
  discriminant is `1`. -/
lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.map (algebraMap R K)).Δ = 1 := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W₀.map (algebraMap R K)).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact (val_eq_one_iff_exists_unit (R := R) _).mpr ⟨hΔ.unit, rfl⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨⟨hint1, fun D _ _ => ?_⟩⟩, hval⟩
  show valuation_Δ_aux R (D • W₀.map (algebraMap R K)) ≤
    valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀.map (algebraMap R K))).2

/-- The reduction of a minimal Weierstrass equation that comes from an integral equation is the
  image of the integral equation in the residue field. -/
lemma reduction_map_eq (W₀ : WeierstrassCurve R) [IsMinimal R (W₀.map (algebraMap R K))] :
    (W₀.map (algebraMap R K)).reduction R = W₀.map (residue R) := by
  have hIM : integralModel R (W₀.map (algebraMap R K)) = W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W₀.map (algebraMap R K))
  unfold reduction
  rw [hIM]

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring, computed on any integral model `W₀` with unit discriminant: it is `1 - a T + q T ^ 2`
  where `q` is the size of the residue field and `q + 1 - a` is the number of points of `W₀`
  over the residue field. -/
theorem localPolynomial_of_isUnit_disc (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K)
    (h : D • V = W₀.map (algebraMap R K)) :
    V.localPolynomial R =
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hmin, hval⟩ := isMinimal_of_isUnit_disc (K := K) W₀ hΔ
  have hgood : (W₀.map (algebraMap R K)).HasGoodReduction R := ⟨hval⟩
  have hell : (W₀.map (algebraMap R K)).IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R =
      ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) →
      W₂.HasGoodReduction R ∧ Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card ((W₀.map (algebraMap R K)).reduction R).toAffine.Point := by
    intro W₂ _ hW₂
    subst hW₂
    obtain ⟨h1, h2⟩ := goodReduction_of_isMinimal (R := R) (W := W₀.map (algebraMap R K))
      (C := (V.exists_isMinimal R).choose * D⁻¹)
    exact ⟨h1.mp hgood, h2⟩
  obtain ⟨hg, hc⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hg, hc, reduction_map_eq]

end MinimalInvariance

section Rationals

open IsDedekindDomain NumberField

/-- The residue field at the place of the rationals attached to a prime `p` is `ZMod p`. -/
lemma nonempty_residueField_equiv (P : Nat.Primes) :
    Nonempty (IsLocalRing.ResidueField
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) ≃+* ZMod (P : ℕ)) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
        ZMod ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := by
    intro v
    have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact ⟨(IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField⟩
  have h := key (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- A Weierstrass curve over the integers, mapped to a ring and then along a ring homomorphism:
  there is only one ring homomorphism from the integers to a ring. -/
lemma map_intCast_map {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) : (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The number of points of a Weierstrass curve is invariant under a ring isomorphism. The
  construction of the bijection is adapted from the reduction file quoted above. -/
lemma card_point_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (V : WeierstrassCurve A) :
    Nat.card (V.map (e : A →+* B)).toAffine.Point = Nat.card V.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : (e : A →+* B) (e.symm x) = x := e.apply_symm_apply x
            have hy : (e : A →+* B) (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

/-- The local polynomial of an elliptic curve over the rationals at a prime `p` not dividing the
  discriminant of an integral model `W`: it is `1 - a T + p T ^ 2` where `p + 1 - a` is the number
  of points of `W` modulo `p`. -/
theorem localPolynomial_at_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : D • E = W.map (Int.castRingHom ℚ)) (P : Nat.Primes)
    (hgood : ¬ ((P : ℕ) : ℤ) ∣ W.Δ) :
    (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm P :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((P : ℕ) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ)) *
            Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  obtain ⟨e⟩ := nonempty_residueField_equiv P
  have hP : Fact (Nat.Prime (P : ℕ)) := ⟨P.2⟩
  have hunit : IsUnit (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ := by
    rw [WeierstrassCurve.map_Δ, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hgood
    have h1 : e (IsLocalRing.residue _
        (Int.castRingHom (v.adicCompletionIntegers ℚ) W.Δ)) = 0 := by
      rw [h0, map_zero]
    rw [eq_intCast, map_intCast, map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have hE : (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.baseChange (v.adicCompletion ℚ) =
        (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
          (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
    change (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.map (algebraMap ℚ (v.adicCompletion ℚ)) = _
    rw [WeierstrassCurve.map_variableChange, h, map_intCast_map, map_intCast_map]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  rw [localPolynomial_of_isUnit_disc _ _ hunit _ hE]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (P : ℕ) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hpts : Nat.card ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
        Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point := by
    rw [map_intCast_map, ← card_point_map_ringEquiv e, map_intCast_map]
  rw [hq, hpts]

/-- The coefficients of the L-function at the powers of a prime `p` not dividing the discriminant
  of an integral model: the coefficient at `p` is given by the point count of the model modulo `p`
  and the coefficients at the powers of `p` satisfy the usual recurrence of order two. -/
theorem LFunction_of_not_dvd_disc (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  have hpoly := localPolynomial_at_prime E W D h ⟨p, hp⟩ hgood
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E ⟨p, hp⟩ k
  have hmul : ((1 - Polynomial.C ((p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one _ _ _ hmul
  have hp1 : E.LFunction p = (p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    have h2 := hpow 1
    rw [pow_one] at h2
    rw [h2, h1]
  refine ⟨hp1, fun k ↦ ?_⟩
  rw [hpow (k + 2), hpow (k + 1), hpow k, hp1]
  exact hrec k

end Rationals

end OMABridge

namespace OMAAE

/-- Good reduction: at a prime not dividing the discriminant of an integral model, the local factor of Mathlib's L-function is given by the point count of that model modulo p. -/
theorem bridge (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ) (h : C • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) :=
  OMABridge.LFunction_of_not_dvd_disc E W C h p hp hgood

end OMAAE


namespace OMACM

/-- The elliptic curve `y² = x³ - 4x` over the rationals (conductor 64, rank 0). -/
abbrev E4 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -4, 0⟩

/-- The same equation over the integers. Its discriminant is `2 ^ 12`. -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩

/-- The coefficients of the theta series: the sum of `a` over the pairs of integers `(a, b)` with
`a ^ 2 + b ^ 2 = n`, `a ≡ 1 (mod 4)` and `b` even. -/
noncomputable def cmCoeff (n : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0), v.1

end OMACM

section cmB_piece

-- Work package B: the number of points of y^2 = x^3 - 4x over ZMod p for an odd prime p
-- (Jacobsthal's theorem).
--
-- Plan of the proof. Write F = ZMod p and chi for the quadratic character of F.
-- Step 0. Every solution of y^2 = x^3 - 4x over F is a nonsingular point, so the number N of
--   points is 1 + (number of solutions) = p + 1 + S with S = sum over x of chi (x^3 - 4x).
-- Step 1. If p = 3 mod 4 then chi (-1) = -1 and x -> -x shows S = -S, so N = p + 1.
-- Step 2. If p = 1 mod 4 put J k = sum over x of chi (x * (x^2 + k)), the Jacobsthal sum.
--   (a) J (k * t^2) = chi t * J k for t nonzero, so (J k)^2 depends only on chi k.
--   (b) sum over k of (J k)^2 = 2 * p * (p - 1), from the evaluation of
--       sum over k of chi ((k + a) * (k + b)), which is p - 1 if a = b and -1 otherwise.
--   (c) hence (J 1)^2 + (J g)^2 = 4 * p for a non-square g; both sums are then even, and
--       S = J (-4) with -4 a nonzero square, so S^2 = (J 1)^2.
--   Then A = -S / 2 and B = J g / 2 satisfy A^2 + B^2 = p and N = p + 1 - 2 * A.
-- All helper statements carry the tag cmB_ in their names; the only definition is W4.

namespace OMACM


/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cmB_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime, the nonsingular points of the reduction of `W4` are
exactly the solutions of `y ^ 2 = x ^ 3 - 4 * x`. -/
theorem cmB_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cmB_ringChar_ne_two p hp2)
  have e1 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := by simp [WeierstrassCurve.map]
  have e2 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := by simp [WeierstrassCurve.map]
  have e3 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := by simp [WeierstrassCurve.map]
  have e4 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₄ = -4 := by simp [WeierstrassCurve.map]
  have e6 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := by simp [WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    -- both derivatives vanish: then `y = 0`, then `8 * x = 0`, then `4 = 0`
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) ^ 3 * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h2)
    have : (2 : ZMod p) ^ 2 = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact pow_ne_zero 2 h2 this

section CharSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cmB_sum_ite_sq_eq (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  simp

/-- A character sum of an odd function vanishes when `χ (-1) = -1`. -/
theorem cmB_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

/-- The square of the quadratic character is the indicator of the nonzero elements. -/
theorem cmB_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

/-- The sum of the squares of the values of the quadratic character is `card F - 1`. -/
theorem cmB_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cmB_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

/-- The sum of `χ (k * (k + c))` over `k` is `-1` for nonzero `c`: for `k ≠ 0` the summand is
`χ (1 + c / k)`, and `k ↦ 1 + c / k` is a bijection of `F` (with `1 / 0 = 0`) sending `0`
to `1`. -/
theorem cmB_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

/-- The sum of `χ ((k + a) * (k + b))` over `k` is `card F - 1` if `a = b` and `-1`
otherwise. -/
theorem cmB_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cmB_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cmB_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

/-- Scaling of the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))` over `x`:
`J (k * t ^ 2) = χ t * J k` for nonzero `t` (substitute `x = t * z`). -/
theorem cmB_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The Jacobsthal sum `J 0` vanishes. -/
theorem cmB_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- An element with a nonzero value of the quadratic character is nonzero. -/
theorem cmB_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

/-- `(J k) ^ 2 = (J 1) ^ 2` for a nonzero square `k`. -/
theorem cmB_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cmB_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

/-- `(J k) ^ 2 = (J g) ^ 2` for non-squares `k` and `g`. -/
theorem cmB_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cmB_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cmB_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

/-- The second moment of the Jacobsthal sums: the sum of `(J k) ^ 2` over `k` is
`2 * card F * (card F - 1)` when `χ (-1) = 1`. -/
theorem cmB_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  -- expand the square
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  -- sum over `k` first
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cmB_sum_char_add_mul_add hF]
  -- `x ^ 2 = y ^ 2` means `y = x` or `y = -x`, two distinct values when `x ≠ 0`
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  -- sum over `y`
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

/-- Jacobsthal: if `χ (-1) = 1` and `g` is a non-square, then
`(J 1) ^ 2 + (J g) ^ 2 = 4 * card F`. -/
theorem cmB_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cmB_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cmB_jac_sq_of_one h]
        ring
      · rw [h, cmB_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cmB_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h

end CharSum

/-- If a sum of two squares of integers is divisible by four then both integers are even. -/
theorem cmB_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

/-- Jacobsthal, final form: in a finite field `F` of odd characteristic with `χ (-1) = 1` there
are integers `A` and `B` with `A ^ 2 + B ^ 2 = card F` such that the sum of
`χ (x ^ 3 - 4 * x)` over `x` equals `-(2 * A)`. -/
theorem cmB_exists_sq_add_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) = -(2 * A) := by
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
  have hmain := cmB_jac_main hF hneg hg
  -- `-4` is a nonzero square
  have h4 : quadraticChar F (-4) = 1 := by
    have : (-4 : F) = -1 * 2 ^ 2 := by ring
    rw [this, map_mul, hneg, quadraticChar_sq_one' (Ring.two_ne_zero hF), mul_one]
  have hS : ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) =
      ∑ x : F, quadraticChar F (x * (x ^ 2 + -4)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    ring
  rw [← cmB_jac_sq_of_one h4, ← hS] at hmain
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cmB_even_of_sq_add_sq hmain
  refine ⟨-A, B, ?_, ?_⟩
  · rw [hA, hB] at hmain
    linarith
  · rw [hA]
    ring

/-- The number of points of the reduction of `W4` modulo an odd prime `p` is
`p + 1` plus the sum of `χ (x ^ 3 - 4 * x)` over `x`. -/
theorem cmB_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - 4 * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => cmB_nonsingular_iff p hp2 xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p, ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - 4 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - 4 * x) + 1 := fun x => cmB_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem card_point_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p % 4 = 3 → Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have hcard := cmB_card_point_eq p hp2
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  · -- `p % 4 = 3`: the character sum vanishes
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) = 0 :=
      cmB_sum_char_odd hneg (fun x => x ^ 3 - 4 * x) (fun x => by ring)
    rw [hS, add_zero] at hcard
    exact_mod_cast hcard
  · -- `p % 4 = 1`: Jacobsthal
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ := cmB_exists_sq_add_sq hF hneg
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    rw [hcard, hS]
    ring

end OMACM

end cmB_piece

section cmC_piece

/-!
The number of points of `y^2 = x^3 - 4x` over `ZMod p` modulo `8`.

For a prime `p` with `p % 4 = 1` the number `N` of points (including the point at infinity) of
the curve `y^2 = x^3 - 4x` over `ZMod p` satisfies `N ≡ p - 1` modulo `8`.

The proof is an elementary orbit count.

* The curve is nonsingular over `ZMod p`, so `N = 1 + T` where `T` is the number of solutions
  `(x, y)` of the equation (`cmC_nonsingular_iff`, `cmC_card_point_eq`).
* There are exactly three solutions with `y = 0` (`cmC_card_filter_zero`), so `T = 3 + card S`
  where `S` is the set of the solutions with `y ≠ 0` (`cmC_card_sol_eq`).
* `card S = 2 * card X` where `X` is the set of the `x` occurring in a solution with `y ≠ 0`
  (`cmC_card_solS_eq`).
* The commuting involutions `x ↦ -x` and `x ↦ -4 / x` act on `X`; the first one and the
  composition `x ↦ 4 / x` have no fixed point in `X`. Hence the number of elements of `X` which
  are not fixed by `x ↦ -4 / x` is divisible by `4` (`cmC_four_dvd_card_filter`,
  `cmC_four_dvd_card_not_fixed`).
* The fixed points of `x ↦ -4 / x` are `2 * i` and `-(2 * i)` where `i ^ 2 = -1`, and they belong
  to `X` exactly when `i` is a square, that is when `p % 8 = 1` (`cmC_isSquare_iff_mod_eight`,
  `cmC_card_fixed`).

Hence `N = 4 + 2 * card X` with `card X ≡ 2` modulo `4` when `p % 8 = 1` and `card X ≡ 0` modulo
`4` when `p % 8 = 5`.
-/

namespace OMACM


section Generic

variable {α : Type*} [DecidableEq α]

/-- If a finite set is the disjoint union of blocks (given by a block function `orb`) whose
cardinalities are all divisible by `k`, then its cardinality is divisible by `k`. -/
theorem cmC_dvd_card_of_blocks (s : Finset α) (orb : α → Finset α) (k : ℕ)
    (hmem : ∀ x ∈ s, x ∈ orb x)
    (hsub : ∀ x ∈ s, orb x ⊆ s)
    (heq : ∀ x ∈ s, ∀ y ∈ orb x, orb y = orb x)
    (hcard : ∀ x ∈ s, k ∣ (orb x).card) : k ∣ s.card := by
  rw [Finset.card_eq_sum_card_image orb s]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have key : s.filter (fun a => orb a = orb x) = orb x := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyx⟩
      rw [← hyx]
      exact hmem y hy
    · intro hy
      exact ⟨hsub x hx hy, heq x hx y hy⟩
  rw [key]
  exact hcard x hx

/-- Let `n` and `t` be two commuting involutions preserving a finite set `s`, such that `n` and
`n ∘ t` have no fixed point in `s`. Then the number of elements of `s` which are not fixed by `t`
is divisible by `4`: these elements are partitioned into the orbits `{x, n x, t x, n (t x)}`. -/
theorem cmC_four_dvd_card_filter (s : Finset α) (n t : α → α)
    (hn : ∀ x, n (n x) = x) (ht : ∀ x, t (t x) = x) (hnt : ∀ x, t (n x) = n (t x))
    (hns : ∀ x ∈ s, n x ∈ s) (hts : ∀ x ∈ s, t x ∈ s)
    (h1 : ∀ x ∈ s, n x ≠ x) (h3 : ∀ x ∈ s, n (t x) ≠ x) :
    4 ∣ (s.filter (fun x => ¬ t x = x)).card := by
  apply cmC_dvd_card_of_blocks _ (fun x => {x, n x, t x, n (t x)})
  · intro x _
    exact Finset.mem_insert_self _ _
  · intro x hx y hy
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxs, hxt⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hxs, hxt⟩
    · refine ⟨hns _ hxs, ?_⟩
      rw [hnt]
      intro h
      apply hxt
      have h' := congrArg n h
      rwa [hn, hn] at h'
    · refine ⟨hts _ hxs, ?_⟩
      rw [ht]
      exact fun h => hxt h.symm
    · refine ⟨hns _ (hts _ hxs), ?_⟩
      rw [hnt, ht]
      intro h
      apply hxt
      have h' := congrArg n h
      rw [hn, hn] at h'
      exact h'.symm
  · intro x _ y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · ext z
      simp only [hn, hnt, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [hn, hnt, ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxs, hxt⟩ := hx
    have e : ({x, n x, t x, n (t x)} : Finset α).card = 4 := by
      rw [Finset.card_eq_four]
      refine ⟨x, n x, t x, n (t x), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · exact fun h => h1 x hxs h.symm
      · exact fun h => hxt h.symm
      · exact fun h => h3 x hxs h.symm
      · intro h
        apply h3 x hxs
        rw [← h, hn]
      · intro h
        apply hxt
        have h' := congrArg n h
        rw [hn, hn] at h'
        exact h'.symm
      · exact fun h => h1 (t x) (hts x hxs) h.symm
    rw [e]

/-- In a field, if a nonzero square times `a` is a square then `a` is a square. -/
theorem cmC_isSquare_of_sq_mul_eq_sq {F : Type*} [Field F] {a c r : F} (hc : c ≠ 0)
    (h : c ^ 2 * a = r ^ 2) : IsSquare a := by
  refine ⟨r / c, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc)]
  linear_combination h

end Generic

section Field

variable (p : ℕ) [Fact p.Prime]

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_two_ne_zero (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- `4` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_four_ne_zero (hp : p % 4 = 1) : (4 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

/-- There is a square root of `-1` modulo a prime `p` with `p % 4 = 1`. -/
theorem cmC_exists_sq_eq_neg_one (hp : p % 4 = 1) : ∃ i : ZMod p, i ^ 2 = -1 ∧ i ≠ 0 := by
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = -1 := by rw [hr]; ring
  refine ⟨r, hr2, ?_⟩
  rintro rfl
  have h1 : (1 : ZMod p) = 0 := by linear_combination hr2
  exact one_ne_zero h1

/-- Over `ZMod p` every solution of the equation is a nonsingular point. -/
theorem cmC_nonsingular_iff (hp : p % 4 = 1) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, eq_intCast, Int.cast_zero, zero_mul, add_zero,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, Int.reduceNeg,
    Int.cast_neg, Int.cast_ofNat, neg_mul, WeierstrassCurve.map_a₆, mul_zero, ne_eq, sub_zero]
  constructor
  · rintro ⟨h, _⟩
    rw [h]
    ring
  · intro h
    refine ⟨by rw [h]; ring, ?_⟩
    by_cases hy : y = 0
    · left
      intro h0
      subst hy
      have h32 : (2 : ZMod p) ^ 5 = 0 := by
        linear_combination 9 * x * h - (3 * x ^ 2 - 8) * h0
      exact pow_ne_zero 5 h2 h32
    · right
      intro h'
      apply hy
      have h2y : 2 * y = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h2y).resolve_left h2

/-- The points of the curve over `ZMod p` are the point at infinity and the solutions of the
equation: the number of points is one more than the number of solutions. -/
theorem cmC_card_point_eq (hp : p % 4 = 1) :
    Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point =
      (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card + 1 := by
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {v : ZMod p × ZMod p // v.2 ^ 2 = v.1 ^ 3 - 4 * v.1} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (cmC_nonsingular_iff p hp x y).mp h⟩
      invFun := fun o => match o with
        | none => .zero
        | some v => .some v.1.1 v.1.2 ((cmC_nonsingular_iff p hp v.1.1 v.1.2).mpr v.2)
      left_inv := by
        rintro (_ | _) <;> rfl
      right_inv := by
        rintro (_ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

/-- The first coordinate of a solution with nonzero second coordinate is nonzero. -/
theorem cmC_ne_zero_of_sq_eq {x y : ZMod p} (hy : y ^ 2 = x ^ 3 - 4 * x) (hy0 : y ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply hy0
  have h : y ^ 2 = 0 := by rw [hy]; ring
  exact (pow_eq_zero_iff two_ne_zero).mp h

/-- There are exactly three solutions with second coordinate zero. -/
theorem cmC_card_filter_zero (hp : p % 4 = 1) :
    ((Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0)).card = 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have key : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0) = {((0 : ZMod p), (0 : ZMod p)), (2, 0), (-2, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have h3 : x * ((x - 2) * (x + 2)) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact ⟨h4, rfl⟩
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · right
          left
          exact ⟨sub_eq_zero.mp h5, rfl⟩
        · right
          right
          exact ⟨eq_neg_of_add_eq_zero_left h5, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, rfl⟩ <;> ring
  rw [key, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    exact h2 (Prod.mk.inj h).1.symm
  · intro h
    have h5 : (0 : ZMod p) = -2 := (Prod.mk.inj h).1
    exact h2 (neg_eq_zero.mp h5.symm)
  · intro h
    have h5 : (2 : ZMod p) = -2 := (Prod.mk.inj h).1
    have h6 : (2 : ZMod p) * 2 = 0 := by linear_combination h5
    exact h2 (mul_self_eq_zero.mp h6)

/-- The number of solutions is three more than the number of solutions with nonzero second
coordinate. Here `S` is the set of the solutions with nonzero second coordinate. -/
theorem cmC_card_sol_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0) :
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card =
      3 + S.card := by
  have hSeq : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => ¬ v.2 = 0) = S := by
    ext v
    rw [hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq]
  rw [← Finset.card_filter_add_card_filter_not (fun v : ZMod p × ZMod p => v.2 = 0),
    cmC_card_filter_zero p hp, hSeq]

/-- Each first coordinate comes from exactly two solutions with nonzero second coordinate. Here
`S` is the set of the solutions with nonzero second coordinate and `X` is the set of their first
coordinates. -/
theorem cmC_card_solS_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p)) (X : Finset (ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0)
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    S.card = 2 * X.card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have hXeq : X = S.image Prod.fst := by
    ext x
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hy0⟩
      exact ⟨(x, y), (hS (x, y)).mpr ⟨hy, hy0⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hS v).mp hv⟩
  rw [hXeq, Finset.card_eq_sum_card_image Prod.fst S, mul_comm]
  apply Finset.sum_const_nat
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [hS] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have key : S.filter (fun a => a.1 = v.1) = {v, (v.1, -v.2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      subst h3
      have h3 : (b - v.2) * (b + v.2) = 0 := by linear_combination h1 - hv1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact Prod.ext rfl (sub_eq_zero.mp h4)
      · right
        exact Prod.ext rfl (eq_neg_of_add_eq_zero_left h4)
    · rintro (rfl | h)
      · exact ⟨⟨hv1, hv2⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨?_, neg_ne_zero.mpr hv2⟩, rfl⟩
        rw [← hv1]
        ring
  rw [key]
  apply Finset.card_pair
  intro h
  have h5 : v.2 = -v.2 := congrArg Prod.snd h
  have h6 : 2 * v.2 = 0 := by linear_combination h5
  exact hv2 ((mul_eq_zero.mp h6).resolve_left h2)

/-- A square root of `-1` is a square exactly when `p` is `1` modulo `8` (Euler criterion). -/
theorem cmC_isSquare_iff_mod_eight (hp : p % 4 = 1) (i : ZMod p) (hi : i ^ 2 = -1)
    (hi0 : i ≠ 0) : IsSquare i ↔ p % 8 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [ZMod.euler_criterion p hi0]
  have hk : p / 2 = 2 * (p / 4) := by omega
  rw [hk, pow_mul, hi]
  constructor
  · intro h
    by_contra hne
    have hodd : Odd (p / 4) := by
      rw [Nat.odd_iff]
      omega
    rw [hodd.neg_one_pow] at h
    apply h2
    linear_combination -h
  · intro h
    have heven : Even (p / 4) := by
      rw [Nat.even_iff]
      omega
    exact heven.neg_one_pow

/-- The number of elements of `X` fixed by `x ↦ -4 / x`: these are `2 * i` and `-(2 * i)` with
`i ^ 2 = -1` when `p % 8 = 1`, and there are none otherwise. Here `X` is the set of the first
coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_card_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    (X.filter (fun x => -4 / x = x)).card = if p % 8 = 1 then 2 else 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  have hsq := cmC_isSquare_iff_mod_eight p hp i hi hi0
  have hmem : ∀ x : ZMod p, x ∈ X.filter (fun x => -4 / x = x) ↔
      (x = 2 * i ∨ x = -(2 * i)) ∧ IsSquare i := by
    intro x
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨y, hy, hy0⟩, hx⟩
      have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
      have hx2 : x ^ 2 = -4 := by
        rw [div_eq_iff hx0] at hx
        linear_combination -hx
      have h3 : (x - 2 * i) * (x + 2 * i) = 0 := by linear_combination hx2 - 4 * hi
      rcases mul_eq_zero.mp h3 with h5 | h5
      · have hx' : x = 2 * i := sub_eq_zero.mp h5
        refine ⟨Or.inl hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y * i) h4
        linear_combination (-(i ^ 2)) * hy - 8 * i * (i ^ 2 - 2) * hi
      · have hx' : x = -(2 * i) := eq_neg_of_add_eq_zero_left h5
        refine ⟨Or.inr hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y) h4
        linear_combination -hy + 8 * i * hi
    · rintro ⟨hx, r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hi0
        rw [hr]
        ring
      rcases hx with rfl | rfl
      · refine ⟨⟨4 * i * r, ?_, mul_ne_zero (mul_ne_zero h4 hi0) hr0⟩, ?_⟩
        · linear_combination (-16 * i ^ 2) * hr + 8 * i * hi
        · rw [div_eq_iff (mul_ne_zero h2 hi0)]
          linear_combination -4 * hi
      · refine ⟨⟨4 * r, ?_, mul_ne_zero h4 hr0⟩, ?_⟩
        · linear_combination (-16) * hr + 8 * i * hi
        · rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2 hi0))]
          linear_combination -4 * hi
  by_cases h8 : p % 8 = 1
  · rw [if_pos h8]
    have hs : IsSquare i := hsq.mpr h8
    have key : X.filter (fun x => -4 / x = x) = {2 * i, -(2 * i)} := by
      ext x
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    rw [key]
    apply Finset.card_pair
    intro h
    have h5 : 2 * (2 * i) = 0 := by linear_combination h
    exact hi0 ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h2)).resolve_left h2)
  · rw [if_neg h8]
    have hs : ¬ IsSquare i := fun h => h8 (hsq.mp h)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hs ((hmem x).mp hx).2

/-- The number of elements of `X` not fixed by `x ↦ -4 / x` is divisible by `4`: they are
partitioned into the orbits `{x, -x, -4 / x, 4 / x}` of four distinct elements. Here `X` is the
set of the first coordinates of the solutions with nonzero second coordinate. -/
theorem cmC_four_dvd_card_not_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    4 ∣ (X.filter (fun x => ¬ -4 / x = x)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  apply cmC_four_dvd_card_filter X (fun x => -x) (fun x => -4 / x)
  · intro x
    exact neg_neg x
  · intro x
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr h4)]
  · intro x
    ring
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    refine ⟨i * y, ?_, mul_ne_zero hi0 hy0⟩
    linear_combination y ^ 2 * hi - hy
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    refine ⟨4 * y * x⁻¹ ^ 2, ?_,
      mul_ne_zero (mul_ne_zero h4 hy0) (pow_ne_zero 2 (inv_ne_zero hx0))⟩
    linear_combination 16 * x⁻¹ ^ 4 * hy +
      (16 * x⁻¹ * (x ^ 2 * x⁻¹ ^ 2 + x * x⁻¹ + 1) - 64 * x⁻¹ ^ 3) * hxu
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    apply cmC_ne_zero_of_sq_eq p hy hy0
    have h5 : 2 * x = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h5).resolve_left h2
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    apply hy0
    have hx2 : x ^ 2 = 4 := by
      rw [neg_eq_iff_eq_neg, div_eq_iff hx0] at h
      linear_combination h
    have h5 : y ^ 2 = 0 := by
      rw [hy]
      linear_combination x * hx2
    exact (pow_eq_zero_iff two_ne_zero).mp h5

end Field

theorem card_point_mod_eight (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) - ((p : ℤ) - 1)) % 8 = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod p × ZMod p), ∀ v : ZMod p × ZMod p,
      v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0 :=
    ⟨Finset.univ.filter (fun v => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0), fun v => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ v)⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (ZMod p), ∀ x : ZMod p,
      x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0 :=
    ⟨S.image Prod.fst, fun x => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, (hS v).mp hv⟩
      · rintro ⟨y, hy⟩
        exact ⟨(x, y), (hS (x, y)).mpr hy, rfl⟩⟩
  have h1 := cmC_card_point_eq p hp
  have h2 := cmC_card_sol_eq p hp S hS
  have h3 := cmC_card_solS_eq p hp S X hS hX
  have h4 := cmC_four_dvd_card_not_fixed p hp X hX
  have h5 := cmC_card_fixed p hp X hX
  have h6 := Finset.card_filter_add_card_filter_not (s := X) (fun x => -4 / x = x)
  obtain ⟨m, hm⟩ := h4
  split_ifs at h5 with h8 <;> omega

end OMACM

end cmC_piece

namespace OMACM2

/-- The elliptic curve `y² = x³ - 2x` over the rationals (conductor 256, rank 1). -/
abbrev E2 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -2, 0⟩

/-- The same equation over the integers. Its discriminant is `2 ^ 9`. -/
abbrev W2 : WeierstrassCurve ℤ := ⟨0, 0, 0, -2, 0⟩

/-- The equation `y² = x³ - 4x` over the integers (used for comparison). -/
abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩

/-- The weight of a pair `(a, b)` with `b` even: the real part of `i ^ (b / 2) * (a + b * i)`. -/
def cm2Weight (a b : ℤ) : ℤ :=
  if b % 8 = 0 then a else if b % 8 = 4 then -a else if b % 8 = 2 then -b else b

/-- The coefficients of the theta series: the sum of the weights of the pairs of integers `(a, b)`
with `a ^ 2 + b ^ 2 = n`, `a ≡ 1 (mod 4)` and `b` even. -/
noncomputable def cm2Coeff (n : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0), cm2Weight v.1 v.2

end OMACM2

section cm2Aa_piece

namespace OMACM2

/-! Package A2a: two elementary facts about the rational points of `E2 : y² = x³ - 2x`.

* `cm2Aa_x_class`: the `x`-coordinate of a rational point with `x ≠ 0` is, up to sign, a square or
  twice a square.
* `cm2Aa_exists_two_smul`: a rational point whose `x`-coordinate is a nonzero square is twice a
  rational point.

Both rest on one descent step, `cm2Aa_rat_sq_class`: if `x * (α * x ^ 2 + β)` is a rational square,
`x ≠ 0`, and the integers `α`, `β` have no odd prime factor, then `x` is, up to sign, a square or
twice a square. (Write `x = a / b` in lowest terms: `a * b * (α * a ^ 2 + β * b ^ 2)` is an integer
square and the only prime that can divide both `a * b` and `α * a ^ 2 + β * b ^ 2` is `2`.)

For the first fact take `α = 1`, `β = -2`. For the second one, let `x = u ^ 2` and
`t = y / u + u ^ 2`; then `2 * t * u ^ 2 = t ^ 2 + 2`, so `t > 0` and `t * (2 * t ^ 2 + 4)` is the
square of `2 * t * u`, and the descent step with `α = 2`, `β = 4` gives `t = s ^ 2` or
`t = 2 * s ^ 2`. In both cases there is a rational `s` with `2 * s ^ 2 * u ^ 2 = 2 * s ^ 4 + 1`
(take the inverse of `s` in the first case), and then `ξ = 2 * s ^ 2 + 2 * s * u`,
`l = 2 * s + u`, `m = -(ξ * u)` satisfy the polynomial identity of
`WeierstrassCurve.Affine.exists_eq_two_smul_iff` (see `cm2Aa_two_smul_of_param`). -/


/-- The curve E2 is in the normal form `y² = cubic`. -/
theorem cm2Aa_isCharNeTwoNF_E2 : (E2 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-- The discriminant of E2 is 512, the ninth power of 2. -/
lemma cm2Aa_discr_E2 : E2.Δ = 512 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve E2 is elliptic: its discriminant 512 is a unit of the rationals. -/
theorem cm2Aa_isElliptic_E2 : E2.IsElliptic :=
  ⟨by rw [cm2Aa_discr_E2]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- The Weierstrass equation of E2 in explicit form. -/
lemma cm2Aa_equation_iff (x y : ℚ) : E2.Equation x y ↔ y ^ 2 = x ^ 3 - 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -2 * x + 0 ↔ y ^ 2 = x ^ 3 - 2 * x
  constructor <;> intro h <;> linear_combination h

/-- A rational number whose square is an integer is an integer. -/
lemma cm2Aa_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then `m` is, up to sign, a square or twice a square. -/
lemma cm2Aa_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
    (hp : ∀ p : ℤ, Prime p → p ∣ m → p ∣ n → p ∣ 2) :
    ∃ s : ℤ, m = s ^ 2 ∨ m = -s ^ 2 ∨ m = 2 * s ^ 2 ∨ m = -(2 * s ^ 2) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, Or.inl (by ring)⟩
  -- write `m = 2 ^ i * m'` with `m'` odd; then `m'` is coprime to `2 ^ i * n`
  obtain ⟨m', hm', hodd⟩ := (Int.finiteMultiplicity_iff.mpr ⟨by decide, hm⟩ :
    FiniteMultiplicity (2 : ℤ) m).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (2 : ℤ) m = i at hm'
  have hcop : IsCoprime m' (2 ^ i * n) := by
    refine IsCoprime.mul_right
      (IsCoprime.pow_right (Int.prime_two.coprime_iff_not_dvd.mpr hodd).symm) ?_
    refine isCoprime_of_prime_dvd ?_ fun z hz hzm hzn ↦ ?_
    · rintro ⟨rfl, -⟩
      exact hodd (dvd_zero _)
    · have hzm' : z ∣ m := by
        rw [hm']
        exact Dvd.dvd.mul_left hzm _
      have h2 : z ∣ 2 := hp z hz hzm' hzn
      exact hodd (((hz.dvd_prime_iff_associated Int.prime_two).mp h2).symm.dvd.trans hzm)
  have heq : m' * (2 ^ i * n) = c ^ 2 := by rw [← h, hm']; ring
  obtain ⟨s, hs⟩ := Int.sq_of_isCoprime hcop heq
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
  · refine ⟨2 ^ k * s, ?_⟩
    rcases hs with hs | hs
    · left; rw [hm', hk, hs]; ring
    · right; left; rw [hm', hk, hs]; ring
  · refine ⟨2 ^ k * s, ?_⟩
    rcases hs with hs | hs
    · right; right; left; rw [hm', hk, hs]; ring
    · right; right; right; rw [hm', hk, hs]; ring

/-- Integer form of the descent step: if `a` and `b` are coprime, `a * b * (α * a ^ 2 + β * b ^ 2)`
is a square and the coefficients `α`, `β` have no odd prime factor, then `a * b` is, up to sign,
a square or twice a square. -/
lemma cm2Aa_int_class_of_coprime {α β a b c : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) (hab : IsCoprime a b)
    (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ s : ℤ, a * b = s ^ 2 ∨ a * b = -s ^ 2 ∨ a * b = 2 * s ^ 2 ∨ a * b = -(2 * s ^ 2) := by
  refine cm2Aa_int_sq_class h fun p hp hpm hpn ↦ ?_
  rcases hp.dvd_or_dvd hpm with ha | hb
  · have h1 : p ∣ β * b ^ 2 :=
      (dvd_add_right (Dvd.dvd.mul_left (dvd_pow ha two_ne_zero) α)).mp hpn
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact hβ p hp h2
    · exact absurd (hab.isUnit_of_dvd' ha (hp.dvd_of_dvd_pow h2)) hp.not_isUnit
  · have h1 : p ∣ α * a ^ 2 :=
      (dvd_add_left (Dvd.dvd.mul_left (dvd_pow hb two_ne_zero) β)).mp hpn
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact hα p hp h2
    · exact absurd (hab.isUnit_of_dvd' (hp.dvd_of_dvd_pow h2) hb) hp.not_isUnit

/-- Rational form of the descent step: if `x * (α * x ^ 2 + β)` is a rational square, `x ≠ 0`,
and the integers `α`, `β` have no odd prime factor, then `x` is, up to sign, a square or twice
a square. -/
lemma cm2Aa_rat_sq_class {α β : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) {x z : ℚ} (hx : x ≠ 0)
    (h : z ^ 2 = x * (α * x ^ 2 + β)) :
    ∃ u : ℚ, u ≠ 0 ∧ (x = u ^ 2 ∨ x = -u ^ 2 ∨ x = 2 * u ^ 2 ∨ x = -(2 * u ^ 2)) := by
  have hb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  -- clear denominators: with `x = a / b` in lowest terms, `a * b * (α * a ^ 2 + β * b ^ 2)` is the
  -- square of the rational number `z * b ^ 2`, which is therefore an integer
  have key : (z * (x.den : ℚ) ^ 2) ^ 2 =
      ((x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num x]
    linear_combination ((x.den : ℚ) ^ 4) * h
  obtain ⟨c, hc⟩ := cm2Aa_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
    exact_mod_cast key.symm
  obtain ⟨s, hs⟩ := cm2Aa_int_class_of_coprime hα hβ x.isCoprime_num_den keyZ
  have hab0 : x.num * (x.den : ℤ) ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr hx) (Int.natCast_ne_zero.mpr x.den_ne_zero)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hab0
    rcases hs with hs | hs | hs | hs <;> exact hs.trans (by ring)
  -- `x = a * b / b ^ 2`, so the class of `a * b` is the class of `x`
  have hxe : ∀ q : ℚ, ((x.num * (x.den : ℤ) : ℤ) : ℚ) = q * (x.den : ℚ) ^ 2 → x = q := by
    intro q hq
    refine mul_right_cancel₀ (pow_ne_zero 2 hb) ?_
    rw [← hq]
    push_cast
    rw [← Rat.mul_den_eq_num x]
    ring
  have hd : ((s : ℚ) / x.den) ^ 2 * (x.den : ℚ) ^ 2 = (s : ℚ) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hb)]
  refine ⟨s / x.den, div_ne_zero (Int.cast_ne_zero.mpr hs0) hb, ?_⟩
  rcases hs with hs | hs | hs | hs
  · exact Or.inl (hxe _ (by rw [hs]; push_cast; linear_combination -hd))
  · exact Or.inr (Or.inl (hxe _ (by rw [hs]; push_cast; linear_combination hd)))
  · exact Or.inr (Or.inr (Or.inl (hxe _ (by rw [hs]; push_cast; linear_combination (-2) * hd))))
  · exact Or.inr (Or.inr (Or.inr (hxe _ (by rw [hs]; push_cast; linear_combination 2 * hd))))

/-- The `x`-coordinate of a rational point of `y² = x³ - 2x` other than `(0, 0)` is, up to sign,
a square or twice a square. -/
theorem cm2Aa_x_class {x y : ℚ} (h : E2.Equation x y) (hx : x ≠ 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (x = u ^ 2 ∨ x = -u ^ 2 ∨ x = 2 * u ^ 2 ∨ x = -(2 * u ^ 2)) := by
  have he := (cm2Aa_equation_iff x y).mp h
  refine cm2Aa_rat_sq_class (α := 1) (β := -2) (z := y) ?_ ?_ hx ?_
  · intro p hp h1
    exact absurd (isUnit_of_dvd_one h1) hp.not_isUnit
  · intro p _ h2
    exact dvd_neg.mp h2
  · rw [he]
    push_cast
    ring

/-- Halving criterion: a rational point of `y² = x³ - 2x` with `x = u²` is twice a rational point
as soon as `u² = s² + 1 / (2 s²)` for some rational `s`, that is `2 s² u² = 2 s⁴ + 1`. -/
lemma cm2Aa_two_smul_of_param {x y : ℚ} (h : E2.Nonsingular x y) {u s : ℚ}
    (hx : x = u ^ 2) (hs : 2 * s ^ 2 * u ^ 2 = 2 * s ^ 4 + 1) :
    ∃ P : E2.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  haveI := cm2Aa_isCharNeTwoNF_E2
  haveI := cm2Aa_isElliptic_E2
  rw [WeierstrassCurve.Affine.exists_eq_two_smul_iff]
  -- `ξ = 2 s² + 2 s u`, `l = 2 s + u`, `m = -(ξ u)`
  refine ⟨2 * s ^ 2 + 2 * s * u, 2 * s + u, -((2 * s ^ 2 + 2 * s * u) * u), ?_⟩
  -- the three coefficient identities
  have c2 : (2 * s + u) ^ 2 - 2 * (2 * s ^ 2 + 2 * s * u) - x = 0 := by
    rw [hx]; ring
  have c1 : (2 * s ^ 2 + 2 * s * u) ^ 2 + 2 * (2 * s ^ 2 + 2 * s * u) * x + 2 +
      2 * (2 * s + u) * (-((2 * s ^ 2 + 2 * s * u) * u)) = 0 := by
    rw [hx]; linear_combination (-2) * hs
  have c0 : (-((2 * s ^ 2 + 2 * s * u) * u)) ^ 2 - (2 * s ^ 2 + 2 * s * u) ^ 2 * x = 0 := by
    rw [hx]; ring
  have hf : E2.f = Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C (-2) * Polynomial.X + Polynomial.C 0 := rfl
  -- the difference of the two sides of the polynomial identity, for arbitrary `ξ`, `l`, `m`
  have key : ∀ ξ l m : ℚ,
      (Polynomial.X - Polynomial.C ξ) ^ 2 * (Polynomial.X - Polynomial.C x) -
        (E2.f - (Polynomial.C l * Polynomial.X + Polynomial.C m) ^ 2) =
      Polynomial.C (l ^ 2 - 2 * ξ - x) * Polynomial.X ^ 2 +
        Polynomial.C (ξ ^ 2 + 2 * ξ * x + 2 + 2 * l * m) * Polynomial.X +
        Polynomial.C (m ^ 2 - ξ ^ 2 * x) := by
    intro ξ l m
    rw [hf]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat]
    ring
  rw [← sub_eq_zero, key, c2, c1, c0]
  simp only [map_zero, zero_mul, add_zero]

/-- A rational point of `y² = x³ - 2x` whose `x`-coordinate is a nonzero square is twice a
rational point. -/
theorem cm2Aa_exists_two_smul {x y : ℚ} (h : E2.Nonsingular x y) (u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) :
    ∃ P : E2.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  have he := (cm2Aa_equation_iff x y).mp h.1
  rw [hx] at he
  -- `t = w + u²` with `w = y / u`, so that `w² = u⁴ - 2` and `t + 2 / t = 2 u²`
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = y / u + u ^ 2 := ⟨_, rfl⟩
  have h2 : 2 * t * u ^ 2 = t ^ 2 + 2 := by
    rw [ht]
    field_simp
    linear_combination -he
  have hu2 : 0 < u ^ 2 := by positivity
  have ht0 : 0 < t := by
    by_contra hneg
    have ht' : t ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr ht') hu2.le, sq_nonneg t]
  -- `t (2 t² + 4) = (2 t u)²`, hence `t` is a square or twice a square
  have h4 : ∀ p : ℤ, Prime p → p ∣ 4 → p ∣ 2 := by
    intro p hp hp4
    have e : (2 : ℤ) * 2 = 4 := by norm_num
    have hp22 : p ∣ 2 * 2 := by
      rw [e]
      exact hp4
    exact (hp.dvd_or_dvd hp22).elim id id
  obtain ⟨s, hs0, hs⟩ := cm2Aa_rat_sq_class (α := 2) (β := 4) (x := t) (z := 2 * t * u)
    (fun p _ hp2 ↦ hp2) h4 ht0.ne' (by push_cast; linear_combination (2 * t) * h2)
  have hs2 : 0 < s ^ 2 := by positivity
  rcases hs with hs | hs | hs | hs
  · -- `t = s²`: the parameter is `1 / s`
    refine cm2Aa_two_smul_of_param h (s := s⁻¹) hx ?_
    rw [hs] at h2
    field_simp
    linear_combination h2
  · exfalso
    rw [hs] at ht0
    linarith
  · -- `t = 2 s²`: the parameter is `s`
    refine cm2Aa_two_smul_of_param h (s := s) hx ?_
    rw [hs] at h2
    linear_combination (1 / 2 : ℚ) * h2
  · exfalso
    rw [hs] at ht0
    linarith

end OMACM2

end cm2Aa_piece

section cm2Ab_piece

namespace OMACM2



/-! Package A2b: the group of rational points of the curve `y² = x³ - 2x` has rank 1.

The two results of this file are

* `OMACM2.isElliptic_E2`: the curve is elliptic, its discriminant being `512`;
* `OMACM2.finrank_point_E2`: its group `Γ` of rational points has rank one.

The proof of the second statement is a complete 2-descent. Let `T = (0, 0)` and `G = (-1, 1)`.

* The points killed by `2` are `0` and `T`, because `2` is not a rational square
  (`cm2Ab_card_ker`).
* Composing the 2-descent homomorphism `μ` of the library with the evaluation at the rational root
  `0` of `X ^ 3 - 2 X` gives a homomorphism `cm2Ab_alpha` from `Γ` to the nonzero rationals modulo
  squares. It maps `(x, y)` with `x ≠ 0` to the class of `x`, and `T` to the class of `-2`.
* Its kernel is `2 Γ`: a point `(x, y)` in the kernel has `x ≠ 0` a square, hence is a double by
  `cm2Aa_exists_two_smul` (package A2a). Its image is `{1, -1, 2, -2}`: this contains the image
  by `cm2Aa_x_class` (package A2a), and the four classes are distinct and are the values at
  `0`, `G`, `G + T`, `T`. Hence `2 Γ` has index `4` (`cm2Ab_index`).
* The Mordell-Weil theorem gives `4 = 2 ^ rank * 2` (`AddSubgroup.index_range_nsmul_of_fg`),
  hence the rank is `1`.
-/

/-- The discriminant of `E2` is `512 = 2 ^ 9`. -/
lemma cm2Ab_discr_E2 : E2.Δ = 512 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `E2` is elliptic: its discriminant `512` is a unit of the rationals. -/
theorem isElliptic_E2 : E2.IsElliptic :=
  ⟨by rw [cm2Ab_discr_E2]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

section cm2Ab_descent

open WeierstrassCurve.Affine Polynomial

attribute [local instance] isElliptic_E2

/-- The curve `E2` has the form `y ^ 2 = cubic`. -/
theorem cm2Ab_isCharNeTwoNF : (E2 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

attribute [local instance] cm2Ab_isCharNeTwoNF

/-! ### Elementary facts on the equation -/

/-- The Weierstrass equation of `E2` in explicit form. -/
lemma cm2Ab_equation_iff (x y : ℚ) : E2.Equation x y ↔ y ^ 2 = x ^ 3 - 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -2 * x + 0 ↔ y ^ 2 = x ^ 3 - 2 * x
  constructor <;> intro h <;> linear_combination h

/-- The cubic `f = X ^ 3 - 2 X` of `E2`, evaluated at a rational number. -/
lemma cm2Ab_eval_f (x : ℚ) : E2.f.eval x = x ^ 3 - 2 * x := by
  rw [eval_f]
  change x ^ 3 + 0 * x ^ 2 + -2 * x + 0 = x ^ 3 - 2 * x
  ring

/-- `2` is not the square of a rational number. -/
lemma cm2Ab_sq_ne_two (w : ℚ) : w ^ 2 ≠ 2 := by
  intro h
  have h2 : IsSquare (2 : ℚ) := ⟨w, by rw [← h, sq]⟩
  exact absurd h2 (by norm_num)

/-- The only rational root of `f = X ^ 3 - 2 X` is `0`. -/
lemma cm2Ab_eval_f_eq_zero_iff (x : ℚ) : E2.f.eval x = 0 ↔ x = 0 := by
  rw [cm2Ab_eval_f]
  constructor
  · intro h
    have h' : x * (x ^ 2 - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0) (cm2Ab_sq_ne_two x)
  · rintro rfl
    norm_num

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm2Ab_nonsingular_T : E2.Nonsingular 0 0 :=
  equation_iff_nonsingular.mp ((cm2Ab_equation_iff 0 0).mpr (by norm_num))

/-- The point `G = (-1, 1)` of infinite order is nonsingular. -/
lemma cm2Ab_nonsingular_G : E2.Nonsingular (-1) 1 :=
  equation_iff_nonsingular.mp ((cm2Ab_equation_iff (-1) 1).mpr (by norm_num))

/-! ### Classes of rational numbers modulo squares -/

/-- The class of a nonzero rational number in the group of nonzero rationals modulo squares. -/
def cm2Ab_cls (q : ℚ) (hq : q ≠ 0) : Units.modPow ℚ 2 :=
  QuotientGroup.mk (Units.mk0 q hq)

/-- The class of a nonzero rational number is trivial iff the number is a square. -/
lemma cm2Ab_cls_eq_one_iff {q : ℚ} (hq : q ≠ 0) : cm2Ab_cls q hq = 1 ↔ IsSquare q :=
  Units.modPow.mk_eq_one_iff_isSquare

lemma cm2Ab_cls_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm2Ab_cls a ha * cm2Ab_cls b hb = cm2Ab_cls (a * b) (mul_ne_zero ha hb) := by
  rw [cm2Ab_cls, cm2Ab_cls, cm2Ab_cls, ← QuotientGroup.mk_mul, Units.mk0_mul]

lemma cm2Ab_cls_congr {a b : ℚ} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    cm2Ab_cls a ha = cm2Ab_cls b hb := by
  subst h
  rfl

/-- Two nonzero rationals have the same class modulo squares iff their product is a square. -/
lemma cm2Ab_cls_eq_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm2Ab_cls a ha = cm2Ab_cls b hb ↔ IsSquare (a * b) := by
  have hinv : (cm2Ab_cls b hb)⁻¹ = cm2Ab_cls b hb :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, Units.modPow.pow_eq_one])
  rw [← cm2Ab_cls_eq_one_iff (mul_ne_zero ha hb), ← cm2Ab_cls_mul ha hb, mul_eq_one_iff_eq_inv,
    hinv]

/-! ### The descent homomorphism -/

/-- Evaluation at the rational root `0` of `f = X ^ 3 - 2 X`, as a ring homomorphism from
`ℚ[X] / (f)` to `ℚ`. -/
noncomputable def cm2Ab_ev : E2.A →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) 0 (by rw [eval₂_id, cm2Ab_eval_f]; norm_num)

lemma cm2Ab_ev_mk (p : ℚ[X]) : cm2Ab_ev (AdjoinRoot.mk E2.f p) = p.eval 0 := by
  rw [cm2Ab_ev, AdjoinRoot.lift_mk, eval₂_id]

/-- The first component of the 2-descent homomorphism: a point `(x, y)` with `x ≠ 0` goes to the
class of `x` modulo squares, and `(0, 0)` goes to the class of `-2`. -/
noncomputable def cm2Ab_alpha : Multiplicative E2.Point →* Units.modPow ℚ 2 :=
  (Units.modPow.map (cm2Ab_ev : E2.A →* ℚ) 2).comp μ

/-- The value of `cm2Ab_alpha` at a point `(x, y)` with `x ≠ 0` is the class of `x`. -/
lemma cm2Ab_alpha_some_of_ne {x y : ℚ} (h : E2.Nonsingular x y) (hx : x ≠ 0) :
    cm2Ab_alpha (Multiplicative.ofAdd (Point.some x y h)) = cm2Ab_cls x hx := by
  have hf : E2.f.eval x ≠ 0 := fun h0 ↦ hx ((cm2Ab_eval_f_eq_zero_iff x).mp h0)
  rw [cm2Ab_alpha, MonoidHom.comp_apply, μ_apply, μ₀_some, μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm2Ab_ev (AdjoinRoot.mk E2.f (C x - X)) = x
  rw [cm2Ab_ev_mk, eval_sub, eval_C, eval_X, sub_zero]

/-- The value of `cm2Ab_alpha` at the point `T = (0, 0)` is the class of `-2`. -/
lemma cm2Ab_alpha_some_zero {y : ℚ} (h : E2.Nonsingular 0 y) :
    cm2Ab_alpha (Multiplicative.ofAdd (Point.some 0 y h)) = cm2Ab_cls (-2) (by norm_num) := by
  have hf : E2.f.eval 0 = 0 := (cm2Ab_eval_f_eq_zero_iff 0).mpr rfl
  rw [cm2Ab_alpha, MonoidHom.comp_apply, μ_apply, μ₀_some, μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm2Ab_ev (AdjoinRoot.mk E2.f (C 0 - X + E2.fCofactor 0)) = -2
  rw [cm2Ab_ev_mk, eval_add, eval_sub, eval_C, eval_X, eval_fCofactor_self]
  change (0 : ℚ) - 0 + (3 * 0 ^ 2 + 2 * 0 * 0 + -2) = -2
  norm_num

/-- The kernel of `cm2Ab_alpha` is the subgroup of doubles. -/
lemma cm2Ab_alpha_eq_one_iff (P : E2.Point) :
    cm2Ab_alpha (Multiplicative.ofAdd P) = 1 ↔ ∃ Q : E2.Point, P = 2 • Q := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, (nsmul_zero 2).symm⟩
    · by_cases hx : x = 0
      · subst hx
        rw [cm2Ab_alpha_some_zero, cm2Ab_cls_eq_one_iff] at hP
        exact absurd hP (by norm_num)
      · rw [cm2Ab_alpha_some_of_ne h hx, cm2Ab_cls_eq_one_iff] at hP
        obtain ⟨r, hr⟩ := hP
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact hx (by rw [hr, mul_zero])
        obtain ⟨Q, hQ⟩ := cm2Aa_exists_two_smul h r hr0 (by rw [hr, sq])
        exact ⟨Q, by convert hQ⟩
  · rintro ⟨Q, rfl⟩
    rw [ofAdd_nsmul, map_pow, Units.modPow.pow_eq_one]

/-- The values of `cm2Ab_alpha` are among the classes of `1`, `-1`, `2`, `-2`. -/
lemma cm2Ab_alpha_mem (P : E2.Point) :
    cm2Ab_alpha (Multiplicative.ofAdd P) ∈
      ({cm2Ab_cls 1 one_ne_zero, cm2Ab_cls (-1) (by norm_num), cm2Ab_cls 2 two_ne_zero,
        cm2Ab_cls (-2) (by norm_num)} : Set (Units.modPow ℚ 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases P with _ | ⟨x, y, h⟩
  · left
    rw [show Multiplicative.ofAdd (Point.zero : E2.Point) = 1 from rfl, map_one, eq_comm,
      cm2Ab_cls_eq_one_iff]
    exact ⟨1, by norm_num⟩
  · by_cases hx : x = 0
    · subst hx
      right; right; right
      exact cm2Ab_alpha_some_zero h
    · rw [cm2Ab_alpha_some_of_ne h hx]
      obtain ⟨u, -, hxu | hxu | hxu | hxu⟩ := cm2Aa_x_class h.1 hx
      · left
        rw [cm2Ab_cls_eq_iff]
        exact ⟨u, by rw [hxu]; ring⟩
      · right; left
        rw [cm2Ab_cls_eq_iff]
        exact ⟨u, by rw [hxu]; ring⟩
      · right; right; left
        rw [cm2Ab_cls_eq_iff]
        exact ⟨2 * u, by rw [hxu]; ring⟩
      · right; right; right
        rw [cm2Ab_cls_eq_iff]
        exact ⟨2 * u, by rw [hxu]; ring⟩

/-- The image of `cm2Ab_alpha` consists of the classes of `1`, `-1`, `2`, `-2`, which are the
values at `0`, `G = (-1, 1)`, `G + T` and `T = (0, 0)`. -/
lemma cm2Ab_range_eq : (cm2Ab_alpha.range : Set (Units.modPow ℚ 2)) =
    {cm2Ab_cls 1 one_ne_zero, cm2Ab_cls (-1) (by norm_num), cm2Ab_cls 2 two_ne_zero,
      cm2Ab_cls (-2) (by norm_num)} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P', rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    exact cm2Ab_alpha_mem P
  · have hG : cm2Ab_cls (-1) (by norm_num) ∈ cm2Ab_alpha.range :=
      MonoidHom.mem_range.mpr ⟨_, cm2Ab_alpha_some_of_ne cm2Ab_nonsingular_G (by norm_num)⟩
    have hT : cm2Ab_cls (-2) (by norm_num) ∈ cm2Ab_alpha.range :=
      MonoidHom.mem_range.mpr ⟨_, cm2Ab_alpha_some_zero cm2Ab_nonsingular_T⟩
    have hGT : cm2Ab_cls 2 two_ne_zero ∈ cm2Ab_alpha.range := by
      have h := cm2Ab_alpha.range.mul_mem hG hT
      rwa [cm2Ab_cls_mul,
        cm2Ab_cls_congr (show (-1 : ℚ) * -2 = 2 by norm_num) _ two_ne_zero] at h
    have h1 : cm2Ab_cls 1 one_ne_zero ∈ cm2Ab_alpha.range := by
      rw [(cm2Ab_cls_eq_one_iff one_ne_zero).mpr ⟨1, by norm_num⟩]
      exact one_mem _
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    exacts [h1, hG, hGT, hT]

/-- The image of `cm2Ab_alpha` has four elements: `-1`, `2`, `-2`, `-4` are not rational
squares. -/
lemma cm2Ab_card_range : Nat.card cm2Ab_alpha.range = 4 := by
  have h : Nat.card cm2Ab_alpha.range =
      (cm2Ab_alpha.range : Set (Units.modPow ℚ 2)).ncard := rfl
  have h34 : cm2Ab_cls 2 two_ne_zero ≠ cm2Ab_cls (-2) (by norm_num) := by
    rw [Ne, cm2Ab_cls_eq_iff]
    norm_num
  have h2 : cm2Ab_cls (-1) (by norm_num) ∉
      ({cm2Ab_cls 2 two_ne_zero, cm2Ab_cls (-2) (by norm_num)} : Set (Units.modPow ℚ 2)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cm2Ab_cls_eq_iff]
    norm_num
  have h1 : cm2Ab_cls 1 one_ne_zero ∉
      ({cm2Ab_cls (-1) (by norm_num), cm2Ab_cls 2 two_ne_zero, cm2Ab_cls (-2) (by norm_num)} :
        Set (Units.modPow ℚ 2)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cm2Ab_cls_eq_iff]
    norm_num
  rw [h, cm2Ab_range_eq, Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_pair h34]

/-- The subgroup of doubles has index `4` in the group of rational points of `E2`. -/
lemma cm2Ab_index : (nsmulAddMonoidHom (α := E2.Point) 2).range.index = 4 := by
  have hker : cm2Ab_alpha.ker = (nsmulAddMonoidHom (α := E2.Point) 2).range.toSubgroup := by
    ext P'
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    rw [MonoidHom.mem_ker, cm2Ab_alpha_eq_one_iff, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
      AddMonoidHom.mem_range]
    simp only [nsmulAddMonoidHom_apply]
    exact exists_congr fun Q ↦ eq_comm
  rw [← AddSubgroup.index_toSubgroup, ← hker, Subgroup.index_ker, cm2Ab_card_range]

/-- A rational point of `E2` is killed by `2` iff it is `0` or `T = (0, 0)`. -/
lemma cm2Ab_two_nsmul_eq_zero_iff (P : E2.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = Point.some 0 0 cm2Ab_nonsingular_T := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
  · rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
    constructor
    · rintro ⟨-, hy⟩
      have hy0 : y = 0 := by
        rw [negY_of_isCharNeTwoNF] at hy
        linarith
      subst hy0
      have hx : x = 0 := by
        have he := (cm2Ab_equation_iff x 0).mp h.1
        apply (cm2Ab_eval_f_eq_zero_iff x).mp
        rw [cm2Ab_eval_f]
        linear_combination -he
      subst hx
      exact Or.inr rfl
    · rintro (h0 | h0)
      · exact absurd h0 (Point.some_ne_zero h)
      · rw [Point.some.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact ⟨rfl, by rw [negY_of_isCharNeTwoNF]; norm_num⟩

/-- The rational points of `E2` killed by `2` are `0` and `T = (0, 0)`. -/
lemma cm2Ab_card_ker : Nat.card (nsmulAddMonoidHom (α := E2.Point) 2).ker = 2 := by
  have hset : ((nsmulAddMonoidHom (α := E2.Point) 2).ker : Set E2.Point) =
      {0, Point.some 0 0 cm2Ab_nonsingular_T} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      cm2Ab_two_nsmul_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := E2.Point) 2).ker =
      ((nsmulAddMonoidHom (α := E2.Point) 2).ker : Set E2.Point).ncard := rfl
  rw [h, hset, Set.ncard_pair (Point.some_ne_zero _).symm]

end cm2Ab_descent

/-- The group of rational points of `E2` has rank one: by the Mordell-Weil theorem the index `4`
of the subgroup of doubles is `2 ^ rank` times the number `2` of points killed by `2`. -/
theorem finrank_point_E2 : Module.finrank ℤ E2.Point = 1 := by
  haveI := isElliptic_E2
  haveI : IsAddFG E2.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have h := AddSubgroup.index_range_nsmul_of_fg E2.Point (n := 2) two_ne_zero
  rw [cm2Ab_index, cm2Ab_card_ker] at h
  have h2 : 2 ^ Module.finrank ℤ E2.Point = 2 ^ 1 := by omega
  exact Nat.pow_right_injective le_rfl h2

end OMACM2

end cm2Ab_piece

section cm2B_piece

namespace OMACM2

-- Work package B2: the number of points of y^2 = x^3 - 2x over ZMod p for an odd prime p
-- (Jacobsthal's theorem).
--
-- Plan of the proof. Write F = ZMod p and chi for the quadratic character of F.
-- Step 0. Every solution of y^2 = x^3 - 2x over F is a nonsingular point, so the number N of
--   points is 1 + (number of solutions) = p + 1 + S with S = sum over x of chi (x^3 - 2x).
-- Step 1. If p = 3 mod 4 then chi (-1) = -1 and x -> -x shows S = -S, so N = p + 1.
-- Step 2. If p = 1 mod 4 put J k = sum over x of chi (x * (x^2 + k)), the Jacobsthal sum.
--   (a) J (k * t^2) = chi t * J k for t nonzero, so (J k)^2 depends only on chi k.
--   (b) sum over k of (J k)^2 = 2 * p * (p - 1), from the evaluation of
--       sum over k of chi ((k + a) * (k + b)), which is p - 1 if a = b and -1 otherwise.
--   (c) hence (J 1)^2 + (J g)^2 = 4 * p for a non-square g; both sums are then even.
--   (d) S = J (-2) and -2 is nonzero. If -2 is a square then S^2 = (J 1)^2, and
--       A = -S / 2, B = J g / 2 for any non-square g. If -2 is not a square, take g = -2 in (c):
--       A = -S / 2, B = J 1 / 2. (Both cases occur: p = 17 and p = 5.)
--   In both cases A^2 + B^2 = p and N = p + 1 - 2 * A.
-- All helper statements carry the tag cm2B_ in their names; the only definition is W2.
-- The package uses no result of another package.


/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cm2B_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime, the nonsingular points of the reduction of `W2` are
exactly the solutions of `y ^ 2 = x ^ 3 - 2 * x`. -/
theorem cm2B_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (W2.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 2 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2B_ringChar_ne_two p hp2)
  have e1 : (W2.map (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := by simp [WeierstrassCurve.map]
  have e2 : (W2.map (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := by simp [WeierstrassCurve.map]
  have e3 : (W2.map (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := by simp [WeierstrassCurve.map]
  have e4 : (W2.map (Int.castRingHom (ZMod p))).toAffine.a₄ = -2 := by simp [WeierstrassCurve.map]
  have e6 : (W2.map (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := by simp [WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    -- both derivatives vanish: then `y = 0`, then `4 * x = 0`, then `2 = 0`
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) ^ 2 * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 h2)
    have : (2 : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact h2 this

section CharSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cm2B_sum_ite_sq_eq (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  simp

/-- A character sum of an odd function vanishes when `χ (-1) = -1`. -/
theorem cm2B_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

/-- The square of the quadratic character is the indicator of the nonzero elements. -/
theorem cm2B_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

/-- The sum of the squares of the values of the quadratic character is `card F - 1`. -/
theorem cm2B_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cm2B_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

/-- The sum of `χ (k * (k + c))` over `k` is `-1` for nonzero `c`: for `k ≠ 0` the summand is
`χ (1 + c / k)`, and `k ↦ 1 + c / k` is a bijection of `F` (with `1 / 0 = 0`) sending `0`
to `1`. -/
theorem cm2B_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

/-- The sum of `χ ((k + a) * (k + b))` over `k` is `card F - 1` if `a = b` and `-1`
otherwise. -/
theorem cm2B_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cm2B_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cm2B_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

/-- Scaling of the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))` over `x`:
`J (k * t ^ 2) = χ t * J k` for nonzero `t` (substitute `x = t * z`). -/
theorem cm2B_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The Jacobsthal sum `J 0` vanishes. -/
theorem cm2B_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- An element with a nonzero value of the quadratic character is nonzero. -/
theorem cm2B_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

/-- `(J k) ^ 2 = (J 1) ^ 2` for a nonzero square `k`. -/
theorem cm2B_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cm2B_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

/-- `(J k) ^ 2 = (J g) ^ 2` for non-squares `k` and `g`. -/
theorem cm2B_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cm2B_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cm2B_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

/-- The second moment of the Jacobsthal sums: the sum of `(J k) ^ 2` over `k` is
`2 * card F * (card F - 1)` when `χ (-1) = 1`. -/
theorem cm2B_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  -- expand the square
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  -- sum over `k` first
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cm2B_sum_char_add_mul_add hF]
  -- `x ^ 2 = y ^ 2` means `y = x` or `y = -x`, two distinct values when `x ≠ 0`
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  -- sum over `y`
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

/-- Jacobsthal: if `χ (-1) = 1` and `g` is a non-square, then
`(J 1) ^ 2 + (J g) ^ 2 = 4 * card F`. -/
theorem cm2B_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cm2B_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cm2B_jac_sq_of_one h]
        ring
      · rw [h, cm2B_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cm2B_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cm2B_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h

end CharSum

/-- If a sum of two squares of integers is divisible by four then both integers are even. -/
theorem cm2B_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

/-- Jacobsthal, final form for an arbitrary nonzero coefficient: in a finite field `F` of odd
characteristic with `χ (-1) = 1`, for every nonzero `k` there are integers `A` and `B` with
`A ^ 2 + B ^ 2 = card F` such that the Jacobsthal sum `J k`, the sum of `χ (x * (x ^ 2 + k))`
over `x`, equals `-(2 * A)`. -/
theorem cm2B_exists_sq_add_sq_jac {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {k : F} (hk : k ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) = -(2 * A) := by
  rcases quadraticChar_dichotomy hk with h | h
  · -- `k` is a square: `(J k) ^ 2 = (J 1) ^ 2`, and `B` comes from any non-square `g`
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hmain := cm2B_jac_main hF hneg hg
    rw [← cm2B_jac_sq_of_one h] at hmain
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
  · -- `k` is not a square: use `g = k`, and `B` comes from `J 1`
    have hmain := cm2B_jac_main hF hneg h
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring

/-- Jacobsthal, final form for the coefficient `-2`: in a finite field `F` of odd characteristic
with `χ (-1) = 1` there are integers `A` and `B` with `A ^ 2 + B ^ 2 = card F` such that the sum
of `χ (x ^ 3 - 2 * x)` over `x` equals `-(2 * A)`. -/
theorem cm2B_exists_sq_add_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x ^ 3 - 2 * x) = -(2 * A) := by
  have h2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr (Ring.two_ne_zero hF)
  obtain ⟨A, B, hAB, hS⟩ := cm2B_exists_sq_add_sq_jac hF hneg h2
  refine ⟨A, B, hAB, ?_⟩
  rw [← hS]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  ring

/-- The number of points of the reduction of `W2` modulo an odd prime `p` is
`p + 1` plus the sum of `χ (x ^ 3 - 2 * x)` over `x`. -/
theorem cm2B_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 2 * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2B_ringChar_ne_two p hp2
  have e : (W2.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - 2 * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => cm2B_nonsingular_iff p hp2 xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p, ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - 2 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - 2 * x) + 1 := fun x => cm2B_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem card_point_mod2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p % 4 = 3 → Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2B_ringChar_ne_two p hp2
  have hcard := cm2B_card_point_eq p hp2
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  · -- `p % 4 = 3`: the character sum vanishes
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 2 * x) = 0 :=
      cm2B_sum_char_odd hneg (fun x => x ^ 3 - 2 * x) (fun x => by ring)
    rw [hS, add_zero] at hcard
    exact_mod_cast hcard
  · -- `p % 4 = 1`: Jacobsthal
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ := cm2B_exists_sq_add_sq hF hneg
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    rw [hcard, hS]
    ring

end OMACM2

end cm2B_piece

section cm2C_piece

namespace OMACM2

-- Work package C2: a congruence modulo p between the numbers of points of y^2 = x^3 - 2x and of
-- y^2 = x^3 - 4x over ZMod p, for a prime p = 1 mod 4.
--
-- Plan of the proof. Write F = ZMod p, chi for the quadratic character of F, m = (p - 1) / 2 and
-- e = (p - 1) / 4, so that m = 2 * e. For an integer d that is not divisible by p let N_d be the
-- number of points of y^2 = x^3 - d x over F, the point at infinity included.
-- Step 1. Every solution of y^2 = x^3 - d x over F is a nonsingular point, so
--   N_d = p + 1 + S_d with S_d = sum over x of chi (x^3 - d x).
-- Step 2. In F, chi z = z ^ m (Euler), so the image of S_d in F is the sum over x of
--   (x^3 - d x) ^ m = sum over j of (m choose j) (-d) ^ (m - j) x ^ (m + 2 j).
-- Step 3. The sum over x in F of x ^ k is -1 if p - 1 divides k and 0 otherwise (k positive).
--   For j between 0 and m only j = e gives a multiple of p - 1, so the image of S_d in F is
--   -(m choose e) (-d) ^ e, and the image of p + 1 - N_d is (m choose e) (-d) ^ e.
-- Step 4. (-2) ^ e * 2 ^ e = (-4) ^ e.
-- All helper statements carry the tag cm2C_ in their names; the only definitions are W2 and W4.
-- No result of another work package is used.



/-- For a natural number `p` different from two, the characteristic of `ZMod p` is not two. -/
theorem cm2C_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Over `ZMod p` with `p` an odd prime not dividing `d`, the nonsingular points of the reduction
of `y ^ 2 = x ^ 3 - d * x` are exactly the solutions of this equation. -/
theorem cm2C_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 - (d : ZMod p) * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have e1 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = -(d : ZMod p) := Int.cast_neg d
  have e6 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := map_zero (Int.castRingHom (ZMod p))
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    -- both derivatives vanish: then `y = 0`, then `2 * d * x = 0`, then `d = 0`
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) * (d : ZMod p) * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hd)
    have : (d : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact hd this

/-- The number of square roots of `a`, written as a sum of indicators, is `χ a + 1`. -/
theorem cm2C_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

/-- The number of points of the reduction of `y ^ 2 = x ^ 3 - d * x` modulo an odd prime `p` not
dividing `d` is `p + 1` plus the sum of `χ (x ^ 3 - d * x)` over `x`. -/
theorem cm2C_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have e : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => cm2C_nonsingular_iff p hp2 d hd xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - (d : ZMod p) * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) + 1 := fun x => cm2C_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- The sum of `x ^ k` over a finite field of cardinality `q`, for a positive exponent `k`, is
`-1` if `q - 1` divides `k` and `0` otherwise. -/
theorem cm2C_sum_pow_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : Finset.univ.map φ = Finset.univ \ {(0 : F)} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, φ, Function.Embedding.coeFn_mk]
    exact isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by
        rw [← hφ, Finset.sum_map]
        rfl
    _ = if Fintype.card F - 1 ∣ k then -1 else 0 := FiniteField.sum_pow_units F k

/-- In a finite field with `4 * e + 1` elements, the sum of `(x ^ 3 - D * x) ^ (2 * e)` over `x`
is `-(2 * e choose e) * (-D) ^ e`. -/
theorem cm2C_sum_cubic_pow {F : Type*} [Field F] [Fintype F] (D : F) (e : ℕ)
    (hq : Fintype.card F = 4 * e + 1) :
    ∑ x : F, (x ^ 3 - D * x) ^ (2 * e) = -(((2 * e).choose e : ℕ) : F) * (-D) ^ e := by
  have he : 0 < e := by
    have := Fintype.one_lt_card (α := F)
    omega
  -- binomial expansion
  have h1 : ∀ x : F, (x ^ 3 - D * x) ^ (2 * e) = ∑ j ∈ Finset.range (2 * e + 1),
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) := by
    intro x
    have hx : x ^ 3 - D * x = x * (x ^ 2 + -D) := by ring
    rw [hx, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul x 2 j]
    ring
  -- the power sums: only `j = e` gives an exponent divisible by `card F - 1 = 4 * e`
  have h2 : ∀ j ∈ Finset.range (2 * e + 1), ∑ x : F,
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) =
      if j = e then -(((2 * e).choose e : ℕ) : F) * (-D) ^ e else 0 := by
    intro j hj
    have hj' : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, cm2C_sum_pow_eq _ (by omega), hq, Nat.add_sub_cancel]
    by_cases hje : j = e
    · subst hje
      have hdvd : 4 * j ∣ 2 * j + 2 * j := ⟨1, by omega⟩
      have hsub : 2 * j - j = j := by omega
      rw [if_pos rfl, if_pos hdvd, hsub]
      ring
    · have hdvd : ¬ 4 * e ∣ 2 * e + 2 * j := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have : 4 * e * 2 ≤ 4 * e * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      rw [if_neg hje, if_neg hdvd, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - d * x` modulo a prime `p = 1 mod 4` not dividing
`d`, read in `ZMod p`: it is `(2 * e choose e) * (-d) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ((((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have hq : Fintype.card (ZMod p) = 4 * ((p - 1) / 4) + 1 := by
    rw [ZMod.card]
    omega
  -- Euler's criterion turns the character sum into a sum of powers
  have hsum : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) : ℤ) : ZMod p) =
      -(((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
    rw [Int.cast_sum, ← cm2C_sum_cubic_pow (d : ZMod p) ((p - 1) / 4) hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
    congr 1
    omega
  have hsub : (p : ℤ) + 1 - ((p : ℤ) + 1 +
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x)) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by ring
  rw [cm2C_card_point_eq p hp2 d hd, hsub, Int.cast_neg, hsum]
  ring

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - 2 * x` modulo a prime `p = 1 mod 4`, read in
`ZMod p`: it is `(2 * e choose e) * (-2) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_W2 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p : ℤ) + 1 - (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * (-2) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have hc : ((2 : ℤ) : ZMod p) = 2 := Int.cast_ofNat 2
  have h := cm2C_trace_eq p hp 2 (by rw [hc]; exact h2)
  rw [hc] at h
  exact h

/-- The trace of Frobenius of `y ^ 2 = x ^ 3 - 4 * x` modulo a prime `p = 1 mod 4`, read in
`ZMod p`: it is `(2 * e choose e) * (-4) ^ e` with `e = (p - 1) / 4`. -/
theorem cm2C_trace_W4 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * (-4) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have hc : ((4 : ℤ) : ZMod p) = 4 := Int.cast_ofNat 4
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h22 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have h := cm2C_trace_eq p hp 4 (by rw [hc]; exact h4)
  rw [hc] at h
  exact h

theorem card_point_congr (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p : ℤ) + 1 - (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) * 2 ^ ((p - 1) / 4) =
      ((((p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) :
        ZMod p)) := by
  have h24 : (-2 : ZMod p) * 2 = -4 := by norm_num
  rw [cm2C_trace_W2 p hp, cm2C_trace_W4 p hp, mul_assoc, ← mul_pow, h24]

end OMACM2

end cm2C_piece

section cm2D_piece

namespace OMACM2

/-! ### D2: the quartic character of 2 (Gauss, Dirichlet)

Let `p = A ^ 2 + B ^ 2` be a prime with `A ≡ 1 (mod 4)` and `B` even, and put `e = (p - 1) / 4`.
We determine `2 ^ e` in `ZMod p` following Dirichlet. Write `a`, `b` for the images of `A`, `B`
in `ZMod p`, so that `a ^ 2 + b ^ 2 = 0` and `a ≠ 0`.

* `p ≡ 1 (mod 4)` (`cm2D_mod_four`), more precisely `p` modulo 16 is given by `A` and `B`
  modulo 8 (`cm2D_emod_sixteen`); this gives `e` modulo 4.
* `(a + b) ^ 2 = 2 * a * b`, hence `(a + b) ^ (2 * e) = 2 ^ e * (a * b) ^ e`.
* By Euler's criterion `(a + b) ^ (2 * e)` is the Legendre symbol of `A + B` modulo `p`. By
  quadratic reciprocity for the Jacobi symbol (`cm2D_legendreSym_eq_jacobiSym`) it is the Jacobi
  symbol `(p / |A + B|)`. Since `2 * p = (A + B) ^ 2 + (A - B) ^ 2` is a square modulo `|A + B|`
  and is coprime to it, `(2 * p / |A + B|) = 1`, so the symbol is `(2 / |A + B|) = χ₈ |A + B|`
  (`cm2D_legendreSym_add`).
* In the same way `a ^ (2 * e)` is the Legendre symbol of `A` modulo `p`, which is
  `(p / |A|) = (B ^ 2 / |A|) = 1` (`cm2D_legendreSym_left`).
* With `f = b / a` one has `f ^ 2 = -1` and `(a * b) ^ e = a ^ (2 * e) * f ^ e = f ^ e`, hence
  `2 ^ e * f ^ e = χ₈ |A + B|`, and `f ^ e` depends only on `e` modulo 4 (`cm2D_field`).
* The eight cases `A ≡ 1, 5 (mod 8)`, `B ≡ 0, 2, 4, 6 (mod 8)` give the result. -/

/-- The square of an integer modulo 16 depends only on the integer modulo 8. -/
theorem cm2D_sq_emod_sixteen (x : ℤ) : x ^ 2 % 16 = (x % 8) ^ 2 % 16 := by
  have h : x ^ 2 = (x % 8) ^ 2 + 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) := by
    have h8 : x = 8 * (x / 8) + x % 8 := by omega
    generalize x / 8 = q at h8 ⊢
    generalize x % 8 = r at h8 ⊢
    rw [h8]
    ring
  rw [h, Int.add_mul_emod_self_left]

/-- `A ^ 2 + B ^ 2` modulo 16 in terms of `A` and `B` modulo 8. -/
theorem cm2D_emod_sixteen (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (p : ℤ) % 16 = ((A % 8) ^ 2 + (B % 8) ^ 2) % 16 := by
  have hA' : A ^ 2 ≡ (A % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen A
  have hB' : B ^ 2 ≡ (B % 8) ^ 2 [ZMOD 16] := cm2D_sq_emod_sixteen B
  have h' := hA'.add hB'
  rw [h] at h'
  exact h'

/-- If `p = A ^ 2 + B ^ 2` with `A ≡ 1 (mod 4)` and `B` even then `p ≡ 1 (mod 4)`. -/
theorem cm2D_mod_four (p : ℕ) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : p % 4 = 1 := by
  have h16 := cm2D_emod_sixteen p A B h
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  have hB8 : B % 8 = 0 ∨ B % 8 = 2 ∨ B % 8 = 4 ∨ B % 8 = 6 := by omega
  rcases hA8 with hA8 | hA8 <;> rcases hB8 with hB8 | hB8 | hB8 | hB8 <;>
    rw [hA8, hB8] at h16 <;> norm_num at h16 <;> omega

/-- If `A ^ 2 + B ^ 2 = p` then the sum of the two squares vanishes in `ZMod p`. -/
theorem cm2D_cast_sq_add_sq (p : ℕ) (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h'
  rw [h', ZMod.natCast_self]

/-- If `p = A ^ 2 + B ^ 2` is prime then `p` does not divide `A`. -/
theorem cm2D_intCast_ne_zero (p : ℕ) [Fact p.Prime] (A B : ℤ) (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ≠ 0 := by
  intro hA0
  have hp : p.Prime := Fact.out
  have hsum := cm2D_cast_sq_add_sq p A B h
  have hB0 : (B : ZMod p) = 0 := by
    rw [hA0] at hsum
    simpa using hsum
  have hdA : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
  have hdB : (p : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0
  have hd : (p : ℤ) ^ 2 ∣ A ^ 2 + B ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hdA 2) (pow_dvd_pow_of_dvd hdB 2)
  rw [h] at hd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hle := Int.le_of_dvd (by omega) hd
  nlinarith

/-- `2` is nonzero modulo a prime `p ≡ 1 (mod 4)`. -/
theorem cm2D_two_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hp : p.Prime := Fact.out
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  have hle := Nat.le_of_dvd (by norm_num) h2'
  have := hp.two_le
  omega

/-- If `p = A ^ 2 + B ^ 2` is a prime `≡ 1 (mod 4)` then `p` does not divide `A + B`. -/
theorem cm2D_add_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (A B : ℤ)
    (h : A ^ 2 + B ^ 2 = p) : ((A + B : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have ha := cm2D_intCast_ne_zero p A B h
  have hsum := cm2D_cast_sq_add_sq p A B h
  push_cast at h0
  have hb : (B : ZMod p) = -(A : ZMod p) := by linear_combination h0
  rw [hb] at hsum
  have h2 : (2 : ZMod p) * (A : ZMod p) ^ 2 = 0 := by linear_combination hsum
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact cm2D_two_ne_zero p hp4 h3
  · exact ha ((pow_eq_zero_iff two_ne_zero).mp h3)

/-- A Jacobi symbol `(c / n)` with `c` a square modulo `n` and coprime to `n` is `1`. -/
theorem cm2D_jacobiSym_eq_one {c y : ℤ} {n : ℕ} (hc : c % n = y ^ 2 % n) (hg : c.gcd n = 1) :
    jacobiSym c n = 1 := by
  have hne : jacobiSym c n ≠ 0 := jacobiSym.ne_zero hg
  rw [jacobiSym.mod_left' hc, jacobiSym.pow_left] at hne ⊢
  rcases jacobiSym.trichotomy y n with h | h | h
  · rw [h] at hne
    exact absurd (by norm_num) hne
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- Quadratic reciprocity: for a prime `p ≡ 1 (mod 4)` and an odd integer `N`,
the Legendre symbol `(N / p)` is the Jacobi symbol `(p / |N|)`. -/
theorem cm2D_legendreSym_eq_jacobiSym (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (N : ℤ)
    (hN : N % 2 = 1) : legendreSym p N = jacobiSym p N.natAbs := by
  have hodd : Odd N.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr hN)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
  rcases Int.natAbs_eq N with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4, one_mul]

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then `A` is a square
modulo `p`: the Legendre symbol `(A / p)` is `(p / |A|) = (B ^ 2 / |A|) = 1`. -/
theorem cm2D_legendreSym_left (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : legendreSym p A = 1 := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 A (by omega)]
  refine cm2D_jacobiSym_eq_one (y := B) ?_ ?_
  · have hd : (A.natAbs : ℤ) ∣ (p : ℤ) - B ^ 2 := by
      rw [← h, add_sub_cancel_right]
      exact Int.natAbs_dvd.mpr (dvd_pow_self A two_ne_zero)
    exact (Int.modEq_iff_dvd.mpr hd).symm
  · rw [Int.gcd_natCast_natCast]
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_
    exact cm2D_intCast_ne_zero p A B h
      ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (Int.natCast_dvd.mpr hd))

/-- If `p = A ^ 2 + B ^ 2` is prime with `A ≡ 1 (mod 4)` and `B` even, then the Legendre symbol
of `A + B` modulo `p` is the value of `χ₈` at `|A + B|`: it is `(p / |A + B|)`, and
`(2 * p / |A + B|) = ((A - B) ^ 2 / |A + B|) = 1`. -/
theorem cm2D_legendreSym_add (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    legendreSym p (A + B) = ZMod.χ₈ ((A + B).natAbs : ZMod 8) := by
  have hp : p.Prime := Fact.out
  have hp4 := cm2D_mod_four p A B hA hB h
  have hodd : Odd (A + B).natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
  rw [cm2D_legendreSym_eq_jacobiSym p hp4 (A + B) (by omega), ← jacobiSym.at_two hodd]
  have h1 : jacobiSym (2 * (p : ℤ)) (A + B).natAbs = 1 := by
    refine cm2D_jacobiSym_eq_one (y := A - B) ?_ ?_
    · have hd : ((A + B).natAbs : ℤ) ∣ 2 * (p : ℤ) - (A - B) ^ 2 := by
        have e : 2 * (p : ℤ) - (A - B) ^ 2 = (A + B) ^ 2 := by
          rw [← h]
          ring
        rw [e]
        exact Int.natAbs_dvd.mpr (dvd_pow_self _ two_ne_zero)
      exact (Int.modEq_iff_dvd.mpr hd).symm
    · have e : (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) := by norm_cast
      rw [e, Int.gcd_natCast_natCast]
      refine Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hodd)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_)
      exact cm2D_add_ne_zero p hp4 A B h
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (A + B) p).mpr (Int.natCast_dvd.mpr hd))
  rw [jacobiSym.mul_left] at h1
  rcases jacobiSym.trichotomy 2 (A + B).natAbs with h2 | h2 | h2 <;>
    rcases jacobiSym.trichotomy p (A + B).natAbs with h3 | h3 | h3 <;>
    rw [h2, h3] at h1 ⊢ <;> norm_num at h1

/-- The value of `χ₈` at the absolute value of an odd integer. -/
theorem cm2D_chi_eight (N : ℤ) :
    (N % 8 = 1 ∨ N % 8 = 7 → ZMod.χ₈ (N.natAbs : ZMod 8) = 1) ∧
    (N % 8 = 3 ∨ N % 8 = 5 → ZMod.χ₈ (N.natAbs : ZMod 8) = -1) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  constructor
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7 := by omega
    rw [if_neg h1, if_pos h2]
  · intro hN
    have h1 : ¬ N.natAbs % 2 = 0 := by omega
    have h2 : ¬ (N.natAbs % 8 = 1 ∨ N.natAbs % 8 = 7) := by omega
    rw [if_neg h1, if_neg h2]

/-- The algebraic heart of Dirichlet's proof, in an arbitrary field: if `a ^ 2 + b ^ 2 = 0`,
`a ≠ 0`, `a ^ (2 * e) = 1` and `(a + b) ^ (2 * e) = s`, then `2 ^ e` is determined by `s` and
by `e` modulo 4. -/
theorem cm2D_field {F : Type*} [Field F] {a b s : F} {e : ℕ} (ha : a ≠ 0)
    (hab : a ^ 2 + b ^ 2 = 0) (h1 : (a + b) ^ (2 * e) = s) (h2 : a ^ (2 * e) = 1) :
    (e % 4 = 0 → (2 : F) ^ e = s) ∧ (e % 4 = 2 → (2 : F) ^ e = -s) ∧
    (e % 4 = 1 → (2 : F) ^ e * a = -s * b) ∧ (e % 4 = 3 → (2 : F) ^ e * a = s * b) := by
  obtain ⟨f, hf⟩ : ∃ f : F, b = f * a := ⟨b / a, by field_simp⟩
  have hf2 : f ^ 2 = -1 := by
    have h0 : a ^ 2 * (f ^ 2 + 1) = 0 := by
      rw [hf] at hab
      linear_combination hab
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) ha
    · linear_combination h
  have hf4 : f ^ 4 = 1 := by linear_combination (f ^ 2 - 1) * hf2
  have key : (2 : F) ^ e * f ^ e = s := by
    have hsq : (a + b) ^ 2 = 2 * f * a ^ 2 := by
      rw [hf] at hab ⊢
      linear_combination hab
    rw [pow_mul, hsq, mul_pow, mul_pow, ← pow_mul, h2, mul_one] at h1
    exact h1
  have hfe : ∀ r, e % 4 = r → f ^ e = f ^ r := by
    intro r hr
    have he : e = 4 * (e / 4) + r := by omega
    rw [he, pow_add, pow_mul, hf4, one_pow, one_mul]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [hfe 0 he, pow_zero, mul_one] at key
    exact key
  · rw [hfe 2 he, hf2] at key
    linear_combination -key
  · rw [hfe 1 he, pow_one] at key
    rw [hf]
    linear_combination (-(f * a)) * key + (2 : F) ^ e * a * hf2
  · rw [hfe 3 he] at key
    rw [hf]
    linear_combination (f * a) * key - (2 : F) ^ e * a * hf4

theorem two_pow_quarter (p : ℕ) [Fact p.Prime] (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) :
    (B % 8 = 0 → (2 : ZMod p) ^ ((p - 1) / 4) = 1) ∧
    (B % 8 = 4 → (2 : ZMod p) ^ ((p - 1) / 4) = -1) ∧
    (B % 8 = 2 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = (B : ZMod p)) ∧
    (B % 8 = 6 → (2 : ZMod p) ^ ((p - 1) / 4) * (A : ZMod p) = -(B : ZMod p)) := by
  have hp4 := cm2D_mod_four p A B hA hB h
  have hpe : p / 2 = 2 * ((p - 1) / 4) := by omega
  have ha := cm2D_intCast_ne_zero p A B h
  have hab := cm2D_cast_sq_add_sq p A B h
  -- Euler's criterion and reciprocity for `A` and for `A + B`
  have h2 : (A : ZMod p) ^ (2 * ((p - 1) / 4)) = 1 := by
    rw [← hpe, ← legendreSym.eq_pow, cm2D_legendreSym_left p A B hA hB h, Int.cast_one]
  have h1 : ((A : ZMod p) + (B : ZMod p)) ^ (2 * ((p - 1) / 4)) =
      ((ZMod.χ₈ ((A + B).natAbs : ZMod 8) : ℤ) : ZMod p) := by
    rw [← hpe, ← Int.cast_add, ← legendreSym.eq_pow, cm2D_legendreSym_add p A B hA hB h]
  obtain ⟨c0, c2, c1, c3⟩ := cm2D_field ha hab h1 h2
  -- the eight cases: `p` modulo 16 gives `(p - 1) / 4` modulo 4, and `A + B` modulo 8 gives `χ₈`
  have h16 := cm2D_emod_sixteen p A B h
  have hchi := cm2D_chi_eight (A + B)
  have hA8 : A % 8 = 1 ∨ A % 8 = 5 := by omega
  refine ⟨fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_, fun hB8 ↦ ?_⟩
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.1 (by omega), Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c0 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c2 (by omega), hchi.1 (by omega), Int.cast_one]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.1 (by omega), Int.cast_one, one_mul]
  · rcases hA8 with hA8 | hA8
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c1 (by omega), hchi.1 (by omega), Int.cast_one, neg_mul, one_mul]
    · rw [hA8, hB8] at h16
      norm_num at h16
      rw [c3 (by omega), hchi.2 (by omega), Int.cast_neg, Int.cast_one, neg_mul, one_mul]

end OMACM2

end cm2D_piece

section cm2K_piece

namespace OMACM2





/-! Package K2: the point count of `y² = x³ - 2x` in terms of the weights (from B2, C2, D2).

Let `p` be a prime with `p % 4 = 1`, let `p = A ^ 2 + B ^ 2` with `A % 4 = 1` and `B` even, and
suppose that the curve `y² = x³ - 4x` has `p + 1 - 2 * A` points modulo `p`. Then the curve
`y² = x³ - 2x` has `p + 1 - (cm2Weight A B + cm2Weight A (-B))` points modulo `p`.

The proof combines three results of other packages:

* `card_point_mod2` (B2): the number of points is `p + 1 - 2 * A'` with `A' ^ 2 + B' ^ 2 = p`;
* `card_point_congr` (C2): modulo `p`, `2 * A' * 2 ^ ((p - 1) / 4) = 2 * A`;
* `two_pow_quarter` (D2): the value of `2 ^ ((p - 1) / 4)` modulo `p` in terms of `(A, B)`.

The arithmetic core is `cm2K_two_mul_eq`: it does not mention curves. A congruence modulo `p`
between two numbers taken from two decompositions of `p` as a sum of two squares is an equality,
because these numbers are small (`cm2K_eq_of_dvd_sub`).
-/

/-- `2` is nonzero modulo a prime `p` with `p % 4 = 1`. -/
theorem cm2K_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

/-- A prime `p` with `p % 4 = 1` is at least `5`. -/
theorem cm2K_five_le (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : 5 ≤ p := by
  have h2 := (Fact.out : p.Prime).two_le
  omega

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x ≡ u` modulo `p`, then `x = u`:
indeed `(x - u) ^ 2 ≤ 2 * (x ^ 2 + u ^ 2) ≤ 4 * p < p ^ 2`. -/
theorem cm2K_eq_of_dvd_sub {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (p : ℤ) ∣ x - u) : x = u := by
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : (x - u) ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (x + u), sq_nonneg y, sq_nonneg v]
  have habs : |x - u| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  have h0 : x - u = 0 := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and `x`, `u` have the same image in
`ZMod p`, then `x = u`. -/
theorem cm2K_eq_of_intCast_eq {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = (u : ZMod p)) : x = u := by
  apply cm2K_eq_of_dvd_sub hp5 hx hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd, sub_self]

/-- If `x ^ 2 + y ^ 2 = p = u ^ 2 + v ^ 2` with `p ≥ 5` and the images of `x` and `u` in `ZMod p`
are opposite, then `x = -u`. -/
theorem cm2K_eq_neg_of_intCast_eq_neg {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ}
    (hx : x ^ 2 + y ^ 2 = p) (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = -(u : ZMod p)) :
    x = -u := by
  have hu' : (-u) ^ 2 + v ^ 2 = (p : ℤ) := by
    rw [← hu]
    ring
  apply cm2K_eq_of_intCast_eq hp5 hx hu'
  rw [hd, Int.cast_neg]

/-- If `x ^ 2 + y ^ 2 = p` with `p ≥ 5` and `y ≠ 0`, then `y` is nonzero modulo `p`:
indeed `y ^ 2 ≤ p < p ^ 2`. -/
theorem cm2K_intCast_ne_zero {p : ℕ} (hp5 : 5 ≤ p) {x y : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hy : y ≠ 0) : (y : ZMod p) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : y ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg x]
  have habs : |y| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  exact hy (Int.eq_zero_of_abs_lt_dvd h0 habs)

/-- If `A ^ 2 + B ^ 2 = p` then `A ^ 2 + B ^ 2 = 0` in `ZMod p`. -/
theorem cm2K_sq_add_sq_eq_zero {p : ℕ} {A B : ℤ} (h : A ^ 2 + B ^ 2 = p) :
    (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := by
  have e : ((A ^ 2 + B ^ 2 : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) := by rw [h]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at e
  exact e

/-- The sum of the weights of `(A, B)` and `(A, -B)`, according to `B` modulo `8`. -/
theorem cm2K_weight_add (A B : ℤ) :
    (B % 8 = 0 → cm2Weight A B + cm2Weight A (-B) = 2 * A) ∧
    (B % 8 = 4 → cm2Weight A B + cm2Weight A (-B) = 2 * -A) ∧
    (B % 8 = 2 → cm2Weight A B + cm2Weight A (-B) = 2 * -B) ∧
    (B % 8 = 6 → cm2Weight A B + cm2Weight A (-B) = 2 * B) := by
  unfold cm2Weight
  refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩ <;> split_ifs <;> omega

/-- The arithmetic core. Let `p = A ^ 2 + B ^ 2 = A' ^ 2 + B' ^ 2` be a prime with `p % 4 = 1`
and `B` even, and let `T` be an element of `ZMod p` with `2 * A' * T = 2 * A`, whose value is
given in terms of `(A, B)` by the formulas of the quartic character of `2`. Then `2 * A'` is the
sum of the weights of `(A, B)` and `(A, -B)`. -/
theorem cm2K_two_mul_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (A B A' B' : ℤ)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p) (h' : A' ^ 2 + B' ^ 2 = p) (T : ZMod p)
    (hc : 2 * (A' : ZMod p) * T = 2 * (A : ZMod p))
    (t0 : B % 8 = 0 → T = 1) (t4 : B % 8 = 4 → T = -1)
    (t2 : B % 8 = 2 → T * (A : ZMod p) = (B : ZMod p))
    (t6 : B % 8 = 6 → T * (A : ZMod p) = -(B : ZMod p)) :
    2 * A' = cm2Weight A B + cm2Weight A (-B) := by
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hAB : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero h
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← h]
    ring
  obtain ⟨w0, w4, w2, w6⟩ := cm2K_weight_add A B
  have hcases : B % 8 = 0 ∨ B % 8 = 4 ∨ B % 8 = 2 ∨ B % 8 = 6 := by omega
  rcases hcases with hb | hb | hb | hb
  · -- `T = 1`, so `2 * A' ≡ 2 * A` and `A' = A`
    have key : (A' : ZMod p) = (A : ZMod p) := by
      apply mul_left_cancel₀ h2
      linear_combination hc - 2 * (A' : ZMod p) * t0 hb
    rw [w0 hb, cm2K_eq_of_intCast_eq hp5 h' h key]
  · -- `T = -1`, so `2 * A' ≡ -(2 * A)` and `A' = -A`
    have key : (A' : ZMod p) = -(A : ZMod p) := by
      apply mul_left_cancel₀ h2
      linear_combination -hc + 2 * (A' : ZMod p) * t4 hb
    rw [w4 hb, cm2K_eq_neg_of_intCast_eq_neg hp5 h' h key]
  · -- `T * A = B`, so `2 * B * A' ≡ 2 * A ^ 2 ≡ -(2 * B ^ 2)` and `A' = -B`
    have hB0 : (B : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 h (by omega)
    have key : (A' : ZMod p) = -(B : ZMod p) := by
      apply mul_left_cancel₀ (mul_ne_zero h2 hB0)
      linear_combination (A : ZMod p) * hc - 2 * (A' : ZMod p) * t2 hb + 2 * hAB
    rw [w2 hb, cm2K_eq_neg_of_intCast_eq_neg hp5 h' hswap key]
  · -- `T * A = -B`, so `2 * B * A' ≡ -(2 * A ^ 2) ≡ 2 * B ^ 2` and `A' = B`
    have hB0 : (B : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 h (by omega)
    have key : (A' : ZMod p) = (B : ZMod p) := by
      apply mul_left_cancel₀ (mul_ne_zero h2 hB0)
      linear_combination -(A : ZMod p) * hc + 2 * (A' : ZMod p) * t6 hb - 2 * hAB
    rw [w6 hb, cm2K_eq_of_intCast_eq hp5 h' hswap key]

theorem card_point_mod2_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (A B : ℤ) (hA : A % 4 = 1)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p)
    (h4 : (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) :
    (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 - (cm2Weight A B + cm2Weight A (-B)) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨A', B', h', hN⟩ := (card_point_mod2 p hp2).2 hp
  have e2 : (p : ℤ) + 1 - (Nat.card (W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * A' := by
    rw [hN]
    ring
  have e4 : (p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * A := by
    rw [h4]
    ring
  have hc : 2 * (A' : ZMod p) * 2 ^ ((p - 1) / 4) = 2 * (A : ZMod p) := by
    have hc0 := card_point_congr p hp
    rw [e2, e4, Int.cast_mul, Int.cast_mul, Int.cast_ofNat] at hc0
    exact hc0
  obtain ⟨t0, t4, t2, t6⟩ := two_pow_quarter p A B hA hB h
  have key : 2 * A' = cm2Weight A B + cm2Weight A (-B) :=
    cm2K_two_mul_eq p hp A B A' B' hB h h' _ hc t0 t4 t2 t6
  rw [hN, key]

end OMACM2

end cm2K_piece

section cm2E_piece

namespace OMACM2



/-! ### Congruences for the index set -/

/-- The pairs (a, b) with a = 1 mod 4 and b even are closed under Gaussian multiplication. -/
lemma cm2E_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * c + -1 * b * d) % 4 = 1 ∧ (a * d + b * c) % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (4 * c' + 1) + -1 * (2 * b') * (2 * d')
      = 4 * (4 * (a' * c') + a' + c' - b' * d') + 1 := by ring
  have h2 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 2 * (4 * (a' * d') + d' + 4 * (b' * c') + b') := by ring
  rw [h1, h2]
  constructor <;> omega

/-- The imaginary part of a product of two such pairs is the sum of the imaginary parts
modulo 8. -/
lemma cm2E_mod_eight {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * d + b * c) % 8 = (b + d) % 8 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 8 * (a' * d' + b' * c') + (2 * b' + 2 * d') := by ring
  rw [h1]
  omega

/-- Cancellation: if (a, b) and the product (a, b) (c, d) are such pairs, then so is (c, d). -/
lemma cm2E_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
    (h1 : (a * c + -1 * b * d) % 4 = 1) (h2 : (a * d + b * c) % 2 = 0) :
    c % 4 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e2 : (4 * a' + 1) * d + 2 * b' * c = 2 * (2 * (a' * d) + b' * c) + d := by ring
  rw [e2] at h2
  have hd : d % 2 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have e1 : (4 * a' + 1) * c + -1 * (2 * b') * (2 * d') = 4 * (a' * c - b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

/-- The norm a ^ 2 + b ^ 2 of such a pair is 1 mod 4. -/
lemma cm2E_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

/-- If a ^ 2 + b ^ 2 is odd then exactly one of a, b is odd. -/
lemma cm2E_mod_parity {a b : ℤ} (h : (a * a - -1 * b * b) % 2 = 1) :
    (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have e : (2 * a') * (2 * a') - -1 * (2 * b') * (2 * b')
        = 2 * (2 * (a' * a') + 2 * (b' * b')) := by ring
    rw [e] at h
    omega
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl ⟨ha, hb⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have e : (2 * a' + 1) * (2 * a' + 1) - -1 * (2 * b' + 1) * (2 * b' + 1)
        = 2 * (2 * (a' * a') + 2 * a' + 2 * (b' * b') + 2 * b' + 1) := by ring
    rw [e] at h
    omega

/-! ### The twist `ψ(a + b i) = i ^ (b / 2) * (a + b i)` -/

/-- The unit `i ^ (b / 2)` of the Gaussian integers attached to an even integer `b`. -/
def cm2E_unit (b : ℤ) : GaussianInt :=
  if b % 8 = 0 then 1 else if b % 8 = 4 then -1 else if b % 8 = 2 then ⟨0, 1⟩ else ⟨0, -1⟩

/-- The twist: `ψ(a + b i) = i ^ (b / 2) * (a + b i)`. -/
def cm2E_psi (α : GaussianInt) : GaussianInt := cm2E_unit α.im * α

/-- The unit depends only on `b` modulo 8. -/
lemma cm2E_unit_congr {b d : ℤ} (h : b % 8 = d % 8) : cm2E_unit b = cm2E_unit d := by
  unfold cm2E_unit
  rw [h]

/-- The unit is multiplicative on the even integers. -/
lemma cm2E_unit_add {b d : ℤ} (hb : b % 2 = 0) (hd : d % 2 = 0) :
    cm2E_unit (b + d) = cm2E_unit b * cm2E_unit d := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have hd' : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by omega
  have e : (b + d) % 8 = (b % 8 + d % 8) % 8 := Int.add_emod b d 8
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rcases hd' with k | k | k | k <;> rw [h, k] <;> decide

/-- The unit of the opposite integer is the conjugate unit. -/
lemma cm2E_unit_neg {b : ℤ} (hb : b % 2 = 0) : cm2E_unit (-b) = star (cm2E_unit b) := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have e : (-b) % 8 = (8 - b % 8) % 8 := by omega
  unfold cm2E_unit
  rw [e]
  rcases hb' with h | h | h | h <;> rw [h] <;> decide

/-- The unit has norm one. -/
lemma cm2E_unit_mul_star (b : ℤ) : cm2E_unit b * star (cm2E_unit b) = 1 := by
  unfold cm2E_unit
  split_ifs <;> decide

/-- The real part of the twist is the weight. -/
lemma cm2E_psi_re (α : GaussianInt) : (cm2E_psi α).re = cm2Weight α.re α.im := by
  unfold cm2E_psi cm2E_unit cm2Weight
  split_ifs
  · rw [one_mul]
  · rw [neg_one_mul, Zsqrtd.re_neg]
  · simp only [Zsqrtd.re_mul]
    ring
  · simp only [Zsqrtd.re_mul]
    ring

/-- The weight does not depend on the sign of an even second argument. -/
lemma cm2E_weight_neg (a : ℤ) {b : ℤ} (hb : b % 2 = 0) : cm2Weight a (-b) = cm2Weight a b := by
  have hb' : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
  have e : (-b) % 8 = (8 - b % 8) % 8 := by omega
  unfold cm2Weight
  rw [e]
  rcases hb' with h | h | h | h <;> rw [h] <;> norm_num

/-- The twist is the identity on the elements whose imaginary part is divisible by 8. -/
lemma cm2E_psi_of_im {α : GaussianInt} (h : α.im % 8 = 0) : cm2E_psi α = α := by
  unfold cm2E_psi cm2E_unit
  rw [if_pos h, one_mul]

/-- The twist of 1 is 1. -/
lemma cm2E_psi_one : cm2E_psi 1 = 1 :=
  cm2E_psi_of_im (by rw [Zsqrtd.im_one]; decide)

/-- The twist is multiplicative on the index set. -/
lemma cm2E_psi_mul {α γ : GaussianInt} (ha : α.re % 4 = 1) (hb : α.im % 2 = 0)
    (hc : γ.re % 4 = 1) (hd : γ.im % 2 = 0) :
    cm2E_psi (α * γ) = cm2E_psi α * cm2E_psi γ := by
  unfold cm2E_psi
  have e : cm2E_unit (α * γ).im = cm2E_unit α.im * cm2E_unit γ.im := by
    rw [← cm2E_unit_add hb hd]
    apply cm2E_unit_congr
    rw [Zsqrtd.im_mul]
    exact cm2E_mod_eight ha hb hc hd
  rw [e]
  ring

/-- The twist commutes with complex conjugation. -/
lemma cm2E_psi_star {α : GaussianInt} (hb : α.im % 2 = 0) :
    cm2E_psi (star α) = star (cm2E_psi α) := by
  unfold cm2E_psi
  rw [Zsqrtd.im_star, cm2E_unit_neg hb, star_mul']

/-- The twist preserves the norm. -/
lemma cm2E_psi_mul_star (α : GaussianInt) : cm2E_psi α * star (cm2E_psi α) = α * star α := by
  unfold cm2E_psi
  rw [star_mul']
  linear_combination (α * star α) * cm2E_unit_mul_star α.im

/-! ### The index set as a set of Gaussian integers -/

/-- The set of the Gaussian integers of norm n with real part 1 mod 4 and even imaginary part. -/
noncomputable def cm2E_Set (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

/-- Membership in the set: the box in the definition is large enough. -/
lemma cm2E_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cm2E_Set n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cm2E_Set
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, h2, h3⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [Zsqrtd.norm_def] at h1
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    have hra : 0 ≤ α.re ^ 2 := sq_nonneg _
    have hrb : 0 ≤ α.im ^ 2 := sq_nonneg _
    have hn : α.re ^ 2 + α.im ^ 2 = n := by linarith
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hn, h2, h3⟩, rfl⟩ <;> linarith

/-- The coefficient is the sum of the weights of the elements of the set. -/
lemma cm2E_coeff_eq_sum (n : ℕ) : cm2Coeff n = ∑ α ∈ cm2E_Set n, cm2Weight α.re α.im := by
  unfold cm2Coeff cm2E_Set
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- The sum of the twists of the elements of the set, as a Gaussian integer. -/
noncomputable def cm2E_Sum (n : ℕ) : GaussianInt := ∑ α ∈ cm2E_Set n, cm2E_psi α

/-- The real part of a finite sum of Gaussian integers. -/
lemma cm2E_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- The imaginary part of a finite sum of Gaussian integers. -/
lemma cm2E_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

/-- The coefficient is the real part of the sum of the twists of the elements of the set. -/
lemma cm2E_sum_re (n : ℕ) : (cm2E_Sum n).re = cm2Coeff n := by
  rw [cm2E_coeff_eq_sum, cm2E_Sum, cm2E_re_sum]
  exact Finset.sum_congr rfl fun α _ => cm2E_psi_re α

/-- The set is stable under complex conjugation. -/
lemma cm2E_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cm2E_Set n) : star α ∈ cm2E_Set n := by
  rw [cm2E_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

/-- The sum of the twists of the elements of the set is a rational integer. -/
lemma cm2E_sum_im (n : ℕ) : (cm2E_Sum n).im = 0 := by
  rw [cm2E_Sum, cm2E_im_sum]
  have h : ∑ α ∈ cm2E_Set n, (cm2E_psi (star α)).im = ∑ α ∈ cm2E_Set n, (cm2E_psi α).im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact cm2E_star_mem ha
    · intro a ha
      exact cm2E_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  have h2 : ∑ α ∈ cm2E_Set n, (cm2E_psi (star α)).im
      = -∑ α ∈ cm2E_Set n, (cm2E_psi α).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [cm2E_psi_star (cm2E_mem_set.mp hα).2.2, Zsqrtd.im_star]
  omega

/-- The set is empty unless n is 1 mod 4. -/
lemma cm2E_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cm2E_Set n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cm2E_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cm2E_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

/-- The coefficient vanishes unless n is 1 mod 4. -/
lemma cm2E_coeff_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cm2Coeff n = 0 := by
  rw [cm2E_coeff_eq_sum, cm2E_set_eq_empty h, Finset.sum_empty]

/-- The coefficient at 0 vanishes. -/
lemma cm2E_coeff_zero : cm2Coeff 0 = 0 :=
  cm2E_coeff_eq_zero (by norm_num)

/-! ### Units and associates -/

/-- A Gaussian integer is a unit exactly when its norm is one. -/
lemma cm2E_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

/-- The units of the Gaussian integers are 1, -1, i, -i. -/
lemma cm2E_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cm2E_norm_eq_one_iff u).mpr hu
  rw [Zsqrtd.norm_def] at h
  obtain ⟨a, b⟩ := u
  simp only at h
  have ha1 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb1 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact absurd h (by norm_num)

/-- Two associated Gaussian integers with real part 1 mod 4 and even imaginary part are equal. -/
lemma cm2E_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cm2E_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, Zsqrtd.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega

/-- A Gaussian integer of odd norm has an associate with real part 1 mod 4, even imaginary part. -/
lemma cm2E_exists_unit {α : GaussianInt} (h : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ (u * α).re % 4 = 1 ∧ (u * α).im % 2 = 0 := by
  rw [Zsqrtd.norm_def] at h
  have hI : IsUnit (⟨0, 1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  have hI' : IsUnit (⟨0, -1⟩ : GaussianInt) := (cm2E_norm_eq_one_iff _).mp rfl
  rcases cm2E_mod_parity h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases (by omega : α.re % 4 = 1 ∨ α.re % 4 = 3) with h4 | h4
    · refine ⟨1, isUnit_one, ?_, ?_⟩
      · rw [one_mul]
        exact h4
      · rw [one_mul]
        exact hb
    · refine ⟨-1, isUnit_one.neg, ?_, ?_⟩
      · simp only [neg_mul, one_mul, Zsqrtd.re_neg]
        omega
      · simp only [neg_mul, one_mul, Zsqrtd.im_neg]
        omega
  · rcases (by omega : α.im % 4 = 1 ∨ α.im % 4 = 3) with h4 | h4
    · refine ⟨⟨0, -1⟩, hI', ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega
    · refine ⟨⟨0, 1⟩, hI, ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega

/-- The only element of norm 1 in the sets is 1. -/
lemma cm2E_set_one : cm2E_Set 1 = {1} := by
  ext α
  rw [cm2E_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cm2E_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cm2E_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

/-- The sum over the elements of norm 1 is 1. -/
lemma cm2E_sum_one : cm2E_Sum 1 = 1 := by
  rw [cm2E_Sum, cm2E_set_one, Finset.sum_singleton, cm2E_psi_one]

/-! ### Products and the coprime factorisation -/

/-- The sets are closed under multiplication. -/
lemma cm2E_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    β * γ ∈ cm2E_Set (m * n) := by
  rw [cm2E_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cm2E_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

/-- The twist of a product of an element of a set and an element of another set. -/
lemma cm2E_psi_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m)
    (hγ : γ ∈ cm2E_Set n) : cm2E_psi (β * γ) = cm2E_psi β * cm2E_psi γ := by
  rw [cm2E_mem_set] at hβ hγ
  exact cm2E_psi_mul hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

/-- Cancellation: if β of norm k and β γ of norm k m are in the sets, so is γ, of norm m. -/
lemma cm2E_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cm2E_Set k)
    (h : β * γ ∈ cm2E_Set (k * m)) : γ ∈ cm2E_Set m := by
  rw [cm2E_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cm2E_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

/-- The sets are closed under powers. -/
lemma cm2E_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) :
    β ^ k ∈ cm2E_Set (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cm2E_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cm2E_mul_mem ih hβ

/-- The twist of a power of an element of the sets. -/
lemma cm2E_psi_pow {n : ℕ} {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) :
    cm2E_psi (β ^ k) = cm2E_psi β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cm2E_psi_one]
  | succ k ih => rw [pow_succ, pow_succ, cm2E_psi_mul_mem (cm2E_pow_mem hβ k) hβ, ih]

/-- The norm of gcd(α, m) is m when the norm of α is m n with m and n coprime. -/
lemma cm2E_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : GaussianInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : GaussianInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : GaussianInt) ∣ (m : GaussianInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : GaussianInt)
  generalize EuclideanDomain.gcdA α (m : GaussianInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : GaussianInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : ((m : GaussianInt)).norm = (m : ℤ) * m := Zsqrtd.norm_natCast m
    rw [← hm, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj]
    have hαα : α * star α = (m : GaussianInt) * n := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα]
      push_cast
      ring
    refine ⟨(n : GaussianInt) * (x * star x) + α * x * star y + y * star α * star x
      + m * (y * star y), ?_⟩
    rw [hgxy, star_add, star_mul, star_mul, star_natCast]
    push_cast
    linear_combination (x * star x) * hαα
  exact Int.dvd_antisymm (GaussianInt.norm_nonneg g) (Int.natCast_nonneg m) h5 h6

/-- Existence of the factorization of an element of the set of norm m n with m and n coprime. -/
lemma cm2E_exists_factor {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α ∈ cm2E_Set (m * n)) : ∃ β ∈ cm2E_Set m, ∃ γ ∈ cm2E_Set n, β * γ = α := by
  have hα' := cm2E_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm4 : α.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    exact cm2E_mod_norm h2 h3
  have hg := cm2E_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : GaussianInt) ∣ α :=
    EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at hg hgdvd
  have hmn : ((m : ℤ) * n) % 4 = 1 := by
    rw [← h1']
    exact hnorm4
  have hm2 : (m : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (m : ℤ) with hm | hm
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 2 * k := ⟨m / 2, by omega⟩
      rw [hk] at hmn
      have e : 2 * k * n = 2 * (k * n) := by ring
      rw [e] at hmn
      omega
    · exact hm
  obtain ⟨u, hu, hu1, hu2⟩ := cm2E_exists_unit (α := g) (by rw [hg]; exact hm2)
  have hβ : u * g ∈ cm2E_Set m := by
    rw [cm2E_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [Zsqrtd.norm_mul, hg, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, cm2E_mem_of_mul_mem hβ hα, hγ.symm⟩

/-- Gaussian integers with coprime norms are coprime. -/
lemma cm2E_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : GaussianInt} (hβ : β.norm = m)
    (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : GaussianInt) * star β, (v : GaussianInt) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hβ]
  have h2 : γ * star γ = ((n : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : GaussianInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : GaussianInt) * h1 + (v : GaussianInt) * h2 + h3

/-- Uniqueness of the factorization. -/
lemma cm2E_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : GaussianInt}
    (hβ : β ∈ cm2E_Set m) (hβ' : β' ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) (hγ' : γ' ∈ cm2E_Set n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [cm2E_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (cm2E_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (cm2E_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    cm2E_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [Zsqrtd.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

/-- The sums are multiplicative for coprime arguments. -/
lemma cm2E_sum_mul {m n : ℕ} (h : m.Coprime n) :
    cm2E_Sum (m * n) = cm2E_Sum m * cm2E_Sum n := by
  have himg : cm2E_Set (m * n) = (cm2E_Set m ×ˢ cm2E_Set n).image
      (fun q : GaussianInt × GaussianInt => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := cm2E_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact cm2E_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : GaussianInt × GaussianInt => q.1 * q.2)
      ((cm2E_Set m ×ˢ cm2E_Set n : Finset (GaussianInt × GaussianInt)) :
        Set (GaussianInt × GaussianInt)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := cm2E_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold cm2E_Sum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun γ hγ =>
    cm2E_psi_mul_mem hβ hγ

/-! ### Powers of a prime `p ≡ 3 (mod 4)` -/

/-- For a prime p = 3 mod 4 the elements of norm p ^ (j + 2) are -p times those of norm p ^ j. -/
lemma cm2E_sum_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    cm2E_Sum (p ^ (j + 2)) = -(p : GaussianInt) * cm2E_Sum (p ^ j) := by
  have hfact : Fact p.Prime := Fact.mk hp
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hpp : -(p : GaussianInt) ∈ cm2E_Set (p * p) := by
    rw [cm2E_mem_set]
    refine ⟨?_, ?_, ?_⟩
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, Nat.cast_mul]
    · rw [Zsqrtd.re_neg, Zsqrtd.re_natCast]
      omega
    · rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
      omega
  have hpsi : cm2E_psi (-(p : GaussianInt)) = -(p : GaussianInt) :=
    cm2E_psi_of_im (by rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]; decide)
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : cm2E_Set (p ^ (j + 2)) =
      (cm2E_Set (p ^ j)).image (fun β => -(p : GaussianInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := cm2E_mem_set.mp hα
      have hdvd : (p : GaussianInt) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        exact Dvd.intro (p ^ (j + 1) : GaussianInt) (by ring)
      have hdvd' : (p : GaussianInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
          rw [← e, Zsqrtd.intCast_dvd] at hd ⊢
          rw [Zsqrtd.re_star, Zsqrtd.im_star, dvd_neg] at hd
          exact hd
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : GaussianInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact cm2E_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact cm2E_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β => -(p : GaussianInt) * β)
      (cm2E_Set (p ^ j) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy
  unfold cm2E_Sum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [cm2E_psi_mul_mem hpp hβ, hpsi]

/-! ### Powers of a prime `p ≡ 1 (mod 4)` -/

/-- A Gaussian integer whose norm is a prime number is prime. -/
lemma cm2E_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cm2E_norm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : a.norm * b.norm = p := by rw [← Zsqrtd.norm_mul, ← hab, h]
    have hn' : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · right
      rw [h1] at hn'
      have h2 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp h2

/-- An element of the sets whose norm is a prime number is not divisible by its conjugate. -/
lemma cm2E_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cm2E_star_mem hw
  rw [cm2E_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cm2E_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cm2E_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

/-- The elements of norm p ^ (k + 1) are w ^ (k + 1) and star w times the elements of norm p ^ k. -/
lemma cm2E_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    cm2E_Set (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cm2E_Set (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cm2E_Set (p ^ (k + 1)) := cm2E_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cm2E_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cm2E_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact Dvd.intro_left _ rfl
      have h1 : star w ^ (k + 1) ∣ star α := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * star c := by
        have e := congrArg star hc
        rw [star_star, star_mul', star_pow, star_star] at e
        exact e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := cm2E_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cm2E_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cm2E_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cm2E_mul_mem hs hβ

/-- The corresponding formula for the sums of the twists. -/
lemma cm2E_sum_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    cm2E_Sum (p ^ (k + 1)) =
      cm2E_psi w ^ (k + 1) + star (cm2E_psi w) * cm2E_Sum (p ^ k) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cm2E_Set (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cm2E_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cm2E_Set (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold cm2E_Sum
  rw [cm2E_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    cm2E_psi_pow hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [cm2E_psi_mul_mem hs hβ, cm2E_psi_star (cm2E_mem_set.mp hw).2.2]

/-- The sum for a prime p is the trace of the twist of any element of the sets of norm p. -/
lemma cm2E_sum_prime {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    cm2E_Sum p = cm2E_psi w + star (cm2E_psi w) := by
  have hs := cm2E_sum_succ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, cm2E_sum_one, mul_one] at hs
  exact hs

/-- The recurrence for the sums at the powers of a prime p which is a norm from the sets. -/
lemma cm2E_sum_rec {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    cm2E_Sum (p ^ (k + 2)) =
      (cm2E_psi w + star (cm2E_psi w)) * cm2E_Sum (p ^ (k + 1))
        - (p : GaussianInt) * cm2E_Sum (p ^ k) := by
  have h1 : cm2E_Sum (p ^ (k + 2)) =
      cm2E_psi w ^ (k + 2) + star (cm2E_psi w) * cm2E_Sum (p ^ (k + 1)) :=
    cm2E_sum_succ hp hw (k + 1)
  have h2 := cm2E_sum_succ hp hw k
  have h3 : cm2E_psi w * star (cm2E_psi w) = (p : GaussianInt) := by
    rw [cm2E_psi_mul_star, ← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
    exact Int.cast_natCast p
  linear_combination h1 + (-(cm2E_psi w)) * h2 - cm2E_Sum (p ^ k) * h3

/-- A prime p = 1 mod 4 is the norm of an element of the sets. -/
lemma cm2E_exists_mem_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : ∃ w, w ∈ cm2E_Set p := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnorm : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp only
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = p := by rw [hab]
    push_cast at e
    linarith
  obtain ⟨u, hu, hu1, hu2⟩ :=
    cm2E_exists_unit (α := ⟨(a : ℤ), (b : ℤ)⟩) (by rw [hnorm]; omega)
  refine ⟨u * ⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [cm2E_mem_set]
  refine ⟨?_, hu1, hu2⟩
  rw [Zsqrtd.norm_mul, hnorm, (cm2E_norm_eq_one_iff u).mpr hu, one_mul]

/-! ### The package statements -/

theorem cm2Coeff_one : cm2Coeff 1 = 1 := by
  rw [← cm2E_sum_re, cm2E_sum_one, Zsqrtd.re_one]

theorem cm2Coeff_mul {m n : ℕ} (h : m.Coprime n) :
    cm2Coeff (m * n) = cm2Coeff m * cm2Coeff n := by
  rw [← cm2E_sum_re, ← cm2E_sum_re, ← cm2E_sum_re, cm2E_sum_mul h, Zsqrtd.re_mul, cm2E_sum_im]
  ring

theorem cm2Coeff_two_pow (j : ℕ) : cm2Coeff (2 ^ (j + 1)) = 0 := by
  apply cm2E_coeff_eq_zero
  rw [pow_succ]
  omega

theorem cm2Coeff_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cm2Coeff (p ^ (j + 2)) = cm2Coeff p * cm2Coeff (p ^ (j + 1)) - (p : ℤ) * cm2Coeff (p ^ j) := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨w, hw⟩ := cm2E_exists_mem_prime hp h1
    rw [← cm2E_sum_re, ← cm2E_sum_re, ← cm2E_sum_re, ← cm2E_sum_re, cm2E_sum_rec hp hw j,
      cm2E_sum_prime hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : cm2Coeff p = 0 := cm2E_coeff_eq_zero (by omega)
    rw [h0, zero_mul, zero_sub, ← cm2E_sum_re, ← cm2E_sum_re, cm2E_sum_three hp h3 j]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

theorem cm2Coeff_prime_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) : cm2Coeff p = 0 := by
  have _ := hp
  apply cm2E_coeff_eq_zero
  omega

theorem cm2Coeff_prime_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (A B : ℤ) (hA : A % 4 = 1)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p) :
    cm2Coeff p = cm2Weight A B + cm2Weight A (-B) := by
  have _ := h1
  have hw : (⟨A, B⟩ : GaussianInt) ∈ cm2E_Set p := by
    rw [cm2E_mem_set]
    refine ⟨?_, hA, hB⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  have hstar : star (cm2E_psi (⟨A, B⟩ : GaussianInt)) = cm2E_psi (⟨A, -B⟩ : GaussianInt) :=
    (cm2E_psi_star (α := (⟨A, B⟩ : GaussianInt)) hB).symm
  rw [← cm2E_sum_re, cm2E_sum_prime hp hw, hstar, Zsqrtd.re_add, cm2E_psi_re, cm2E_psi_re]

end OMACM2

end cm2E_piece

section cm2F_piece

namespace OMACM2

/- Package F2 of the project on the curve y^2 = x^3 - 2x over the rationals: additive reduction
  at the prime 2. The coefficients of the L-function of Mathlib at the powers of 2 vanish.

  The package theorem is LFunction_E2_two_pow, at the end of the file; the helper lemmas are
  named cm2F_*. The file is adapted from the file cmE_final.lean of the first project (curve
  y^2 = x^3 - 4x, namespace OMACME). Outline of the proof:
  (1) the coefficient of the L-function at 2 ^ k is the coefficient of index k of the local
      power series at the place of 2 (cm2F_LFunction_prime_pow);
  (2) the maximal ideal of the completed integers at the place of 2 is generated by 2
      (cm2F_maximalIdeal_two, transported from the 2-adic integers of Mathlib);
  (3) over a discrete valuation ring with uniformizer 2 the equation y^2 = x^3 - 2x is minimal:
      its discriminant is 2 ^ 9, and the discriminant of an integral Weierstrass equation changes
      by the twelfth power of the parameter u of the variable change, whereas 9 < 12
      (cm2F_isMinimal_of_uniformizer_two); its invariant c4 is 2 ^ 5 * 3;
  (4) two minimal equations are related by a variable change whose parameter u has valuation 1
      (cm2F_val_u_eq_one_of_isMinimal), so the minimal equation chosen by Mathlib has a
      discriminant and an invariant c4 of positive order as well: the reduction is neither good
      nor multiplicative and the local polynomial is 1
      (cm2F_localPolynomial_eq_one_of_isMinimal, cm2F_localPolynomial_two);
  (5) the inverse of the power series 1 is 1, whose coefficients of positive index vanish.
  This package uses no result of the other packages. -/


section cm2F_PrimePowers

/- Prime power coefficients of the L-function. This section is copied from the section
  PrimePowers of the file cmE_final.lean of the first project (namespace OMACME), which copied
  it from the file bridge_final.lean (namespace OMABridge) of that project. -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem cm2F_mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem cm2F_one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem cm2F_mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R]
    (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime)
    (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [cm2F_mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem cm2F_prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using cm2F_one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, cm2F_mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem cm2F_ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem cm2F_card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem cm2F_northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [cm2F_card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The constant coefficient of the local power series. -/
theorem cm2F_constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
  series at that prime. -/
theorem cm2F_LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := cm2F_northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ cm2F_constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ cm2F_card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, cm2F_mul_apply_prime_pow_of_trivial _ _ p.2
    (cm2F_prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine cm2F_ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end cm2F_PrimePowers

section cm2F_MinimalInvariance

/- Minimal Weierstrass equations over a discrete valuation ring. The first two lemmas of this
  section are copied from the section MinimalInvariance of the file cmE_final.lean of the first
  project. The minimality of the equation y^2 = x^3 - 2x is new: it only uses the discriminant. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Two minimal Weierstrass equations of an elliptic curve over a discrete valuation ring are
  related by a variable change whose parameter `u` has valuation `1`. -/
lemma cm2F_val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hΔ0 : v W.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (W.isElliptic_iff.mp hE).ne_zero
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
    exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
  have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
  rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
  · exfalso
    have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this
  · exact heq
  · exfalso
    have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
      pow_lt_pow_left₀ hgt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this

/-- The local polynomial of an elliptic curve `V` over the fraction field of a discrete valuation
  ring is `1` as soon as some minimal Weierstrass equation `W` of `V` has additive reduction, in
  the sense that the valuations of its discriminant and of its invariant `c₄` are smaller
  than `1`: the minimal equation chosen by Mathlib is related to `W` by a variable change whose
  parameter `u` has valuation `1`, so it has the same two valuations. -/
theorem cm2F_localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
    (W : WeierstrassCurve K) [IsMinimal R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1)
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1)
    (D : VariableChange K) (h : D • V = W) :
    V.localPolynomial R = 1 := by
  have hell : W.IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R = ((V.exists_isMinimal R).choose * D⁻¹) • W := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ < 1 := by
    intro W₂ _ hW₂
    subst hW₂
    have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((((V.exists_isMinimal R).choose * D⁻¹).u : Kˣ) : K) = 1 :=
      cm2F_val_u_eq_one_of_isMinimal (R := R) (W := W)
        (C := (V.exists_isMinimal R).choose * D⁻¹)
    constructor
    · rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hΔ
    · rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hc₄
  obtain ⟨h1, h2⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg (fun hg => h1.ne hg.goodReduction),
    if_neg (fun hs => h2.ne hs.multiplicativeReduction),
    if_neg (fun hm => h2.ne hm.multiplicativeReduction)]

/-- In a discrete valuation ring with uniformizer `2`, the nonunits are the multiples of `2`. -/
lemma cm2F_not_isUnit_iff_two_dvd (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (x : R) : ¬ IsUnit x ↔ (2 : R) ∣ x := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, h2, Ideal.mem_span_singleton]

/-- The Weierstrass equation `y ^ 2 = x ^ 3 - 2 x` over a discrete valuation ring with uniformizer
  `2` is minimal, and the valuations of its discriminant `2 ^ 9` and of its invariant
  `c₄ = 2 ^ 5 * 3` are smaller than `1`. Indeed a variable change with parameter `u` to another
  integral equation with a discriminant of smaller order would have `u` of positive order, and
  the new discriminant times `u ^ 12` would be `2 ^ 9`, which is impossible since `9 < 12`. -/
theorem cm2F_isMinimal_of_uniformizer_two
    (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    IsMinimal R ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have h2nu : ¬ IsUnit (2 : R) := (cm2F_not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl
  have h2ne : (2 : R) ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field R
    rw [h2, h0]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hΔ₀ : (⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve R).Δ = 512 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  have hc₀ : (⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve R).c₄ = 96 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, -2, 0⟩
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨⟨hint1, fun C hC _ => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨W₁, hW₁⟩ := hC.integral
    have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        rw [← hr] at hlt
        exact (valuation_lt_one_iff_mem _ _).mp hlt
      rw [h2, Ideal.mem_span_singleton] at hrm
      obtain ⟨r', rfl⟩ := hrm
      have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (2 * r') = 1 := by
        rw [hr]
        exact Units.inv_mul C.u
      have hΔ₁ : W₁.Δ * (2 * r') ^ 12 = 512 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h512 : (512 : R) ≠ 0 := by
        have h : (512 : R) = 2 ^ 9 := by norm_num
        rw [h]
        exact pow_ne_zero 9 h2ne
      have hone : (2 : R) * (4 * r' ^ 12 * W₁.Δ) = 1 := by
        apply mul_left_cancel₀ h512
        linear_combination hΔ₁
      exact h2nu (IsUnit.of_mul_eq_one _ hone)
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (512 : R) ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨256, by norm_num⟩
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (96 : R) ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨48, by norm_num⟩

end cm2F_MinimalInvariance

section cm2F_Rationals

/- The place of 2 of the rationals. The three lemmas on the maximal ideal are copied from the
  section Rationals of the file cmE_final.lean of the first project. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The maximal ideal of the completed integers at a finite place of the rationals is generated
  by the corresponding prime number: transport of the same statement for the `p`-adic integers
  of Mathlib. -/
lemma cm2F_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set e : v.adicCompletionIntegers ℚ ≃+*
      ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
    ← MulEquiv.isUnit_map (f := e), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast e, map_dvd_iff]

/-- The maximal ideal of the completed integers at the place of the rationals attached to a
  prime number `p` is generated by `p`. -/
lemma cm2F_maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := cm2F_maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- The maximal ideal of the completed integers at the place `2` of the rationals is generated
  by `2`. -/
lemma cm2F_maximalIdeal_two :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = Ideal.span {2} := by
  have h := cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨2, Nat.prime_two⟩
  rw [h, Nat.cast_ofNat]

/-- The local polynomial at `2` of the curve `y ^ 2 = x ^ 3 - 2 x` over the rationals is `1`:
  the reduction is additive. -/
theorem cm2F_localPolynomial_two :
    ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  obtain ⟨hmin, hΔ, hc₄⟩ := cm2F_isMinimal_of_uniformizer_two (R := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) cm2F_maximalIdeal_two
  have hE : (⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  have hell : ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  refine cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄ 1 ?_
  rw [one_smul]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]

end cm2F_Rationals

/- The final statement. The local power series at the place of 2 is the inverse of the local
  polynomial 1, that is 1, and the coefficient of the L-function at 2 ^ (j + 1) is its
  coefficient of index j + 1. -/

theorem LFunction_E2_two_pow (j : ℕ) : E2.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm2F_LFunction_prime_pow E2 ⟨2, Nat.prime_two⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [cm2F_localPolynomial_two, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end OMACM2

end cm2F_piece

section cm2G_piece

namespace OMACM2

-- The theta series attached to the elliptic curve y^2 = x^3 - 2x (work package G2).
--
-- We study g(t) = sum over n of cm2Coeff n * exp (-pi n t / 8), where cm2Coeff n is the sum of the
-- weights cm2Weight a b over the pairs of integers (a, b) with a ^ 2 + b ^ 2 = n, a = 1 mod 4 and
-- b even. With q = exp (-pi t / 8), the series splits according to b mod 8 as
--   g(t) = A(t) * C(t) + E(t) * D(t),
--   A(t) = sum over a = 1 mod 4 of a * q ^ (a ^ 2)            = 4 * oddKernel (1 / 4) (2 t),
--   C(t) = sum over k of (-1) ^ k * q ^ (16 k ^ 2)            = cosKernel (1 / 2) (2 t),
--   E(t) = sum over a = 1 mod 4 of q ^ (a ^ 2)                = evenKernel (1 / 4) (2 t)
--                                                             = evenKernel (1 / 2) (t / 2) / 2,
--   D(t) = sum over b = 2 mod 4 of s(b) * b * q ^ (b ^ 2)     = -16 * oddKernel (1 / 4) (8 t),
--          where s(b) = -1 if b = 2 mod 8 and s(b) = 1 if b = 6 mod 8,
-- with the kernels of the Hurwitz zeta files of Mathlib. The functional equations of the kernels
-- exchange the two products and give g(1 / t) = -t ^ 2 * g(t).
--
-- Main results: abs_cm2Coeff_le, theta2_functional_equation.
-- The names of all auxiliary declarations start with cm2G_.



-- Part 1: the fibers and the bound for the coefficients.

/-- The finite set of pairs over which cm2Coeff n sums. -/
noncomputable def cm2G_fiber (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)

lemma cm2G_coeff_eq (n : ℕ) : cm2Coeff n = ∑ v ∈ cm2G_fiber n, cm2Weight v.1 v.2 := rfl

/-- The box condition in the definition of the fiber is automatic. -/
lemma cm2G_mem_fiber {n : ℕ} {v : ℤ × ℤ} :
    v ∈ cm2G_fiber n ↔ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0 := by
  unfold cm2G_fiber
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have h1 : v.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.2, h.1]
    have h2 : v.2 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, h.1]
    have h3 : v.1 ≤ v.1 ^ 2 := Int.le_self_sq v.1
    have h4 : -v.1 ≤ v.1 ^ 2 := by
      have := Int.le_self_sq (-v.1)
      rwa [neg_sq] at this
    have h5 : v.2 ≤ v.2 ^ 2 := Int.le_self_sq v.2
    have h6 : -v.2 ≤ v.2 ^ 2 := by
      have := Int.le_self_sq (-v.2)
      rwa [neg_sq] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- For a point of the fiber, the absolute value of the first coordinate lies in [1, sqrt n]. -/
lemma cm2G_natAbs_fst_mem {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ cm2G_fiber n) :
    v.1.natAbs ∈ Finset.Icc 1 (Nat.sqrt n) := by
  rw [cm2G_mem_fiber] at hv
  obtain ⟨h1, h2, -⟩ := hv
  rw [Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  rw [Nat.le_sqrt]
  have h4 : (v.1.natAbs : ℤ) * v.1.natAbs ≤ n := by
    rw [Int.natAbs_mul_self']
    nlinarith [sq_nonneg v.2]
  exact_mod_cast h4

/-- For a point of the fiber, the absolute value of the second coordinate is at most sqrt n. -/
lemma cm2G_natAbs_snd_le {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ cm2G_fiber n) :
    v.2.natAbs ≤ Nat.sqrt n := by
  rw [cm2G_mem_fiber] at hv
  obtain ⟨h1, -, -⟩ := hv
  rw [Nat.le_sqrt]
  have h4 : (v.2.natAbs : ℤ) * v.2.natAbs ≤ n := by
    rw [Int.natAbs_mul_self']
    nlinarith [sq_nonneg v.1]
  exact_mod_cast h4

/-- The fiber has at most 2 * sqrt n elements: (a, b) is determined by |a| and the sign of b. -/
lemma cm2G_card_fiber_le (n : ℕ) : (cm2G_fiber n).card ≤ 2 * Nat.sqrt n := by
  have h := Finset.card_le_card_of_injOn (s := cm2G_fiber n)
    (t := Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.range 2)
    (fun v : ℤ × ℤ ↦ (v.1.natAbs, if 0 ≤ v.2 then 0 else 1))
    (fun v hv ↦ by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨cm2G_natAbs_fst_mem hv, ?_⟩
      split_ifs <;> norm_num)
    (by
      intro v hv w hw hvw
      simp only [Finset.mem_coe, cm2G_mem_fiber] at hv hw
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨h1, h2⟩ := hvw
      have e1 : v.1 = w.1 := by omega
      have e2 : v.2 ^ 2 = w.2 ^ 2 := by
        have := hv.1
        have := hw.1
        rw [e1] at *
        linarith
      have e3 : v.2 = w.2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with h | h
        · exact h
        · split_ifs at h2 <;> omega
      exact Prod.ext e1 e3)
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at h
  omega

/-- On the fiber the weight is at most sqrt n in absolute value. -/
lemma cm2G_abs_weight_le {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ cm2G_fiber n) :
    |cm2Weight v.1 v.2| ≤ (Nat.sqrt n : ℤ) := by
  have h1 := cm2G_natAbs_fst_mem hv
  rw [Finset.mem_Icc] at h1
  have h2 := cm2G_natAbs_snd_le hv
  have h3 : |v.1| ≤ (Nat.sqrt n : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.2
  have h4 : |v.2| ≤ (Nat.sqrt n : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  unfold cm2Weight
  split_ifs
  · exact h3
  · rw [abs_neg]
    exact h3
  · rw [abs_neg]
    exact h4
  · exact h4

/-- The sharper bound: the fiber has at most 2 * sqrt n elements, of weight at most sqrt n. -/
lemma cm2G_abs_coeff_le_two (n : ℕ) : |cm2Coeff n| ≤ 2 * n := by
  rw [cm2G_coeff_eq]
  have h1 : |∑ v ∈ cm2G_fiber n, cm2Weight v.1 v.2| ≤ ∑ v ∈ cm2G_fiber n, |cm2Weight v.1 v.2| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ v ∈ cm2G_fiber n, |cm2Weight v.1 v.2| ≤ ∑ _v ∈ cm2G_fiber n, (Nat.sqrt n : ℤ) :=
    Finset.sum_le_sum fun v hv ↦ cm2G_abs_weight_le hv
  have h3 : ∑ _v ∈ cm2G_fiber n, (Nat.sqrt n : ℤ) = (cm2G_fiber n).card * (Nat.sqrt n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ((cm2G_fiber n).card : ℤ) * (Nat.sqrt n : ℤ) ≤ 2 * n := by
    have h5 := cm2G_card_fiber_le n
    have h6 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h7 : (cm2G_fiber n).card * Nat.sqrt n ≤ 2 * n := by
      calc (cm2G_fiber n).card * Nat.sqrt n ≤ (2 * Nat.sqrt n) * Nat.sqrt n :=
            Nat.mul_le_mul_right _ h5
        _ = 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left _ h6
    exact_mod_cast h7
  linarith

theorem abs_cm2Coeff_le (n : ℕ) : |cm2Coeff n| ≤ 3 * n := by
  have h := cm2G_abs_coeff_le_two n
  have h8 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  linarith

-- Part 2: identities between the kernels.

/-- The series sum over k of (4 k + 1) * exp (-pi (4 k + 1) ^ 2 x) in terms of the odd kernel. -/
lemma cm2G_hasSum_theta1_odd {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := (HurwitzZeta.hasSum_int_oddKernel (1 / 4) (x := 16 * x) (by positivity)).mul_left 4
  refine h.congr_fun fun k ↦ ?_
  rw [show -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (16 * x) =
    -Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x by ring]
  ring

lemma cm2G_sin_quarter_int (k : ℤ) :
    Real.sin (2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1) = Real.pi / 2 + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

lemma cm2G_natAbs_mul_sin (k : ℤ) :
    (((4 * k + 1).natAbs : ℕ) : ℝ) *
      Real.sin (2 * Real.pi * (1 / 4) * (((4 * k + 1).natAbs : ℕ) : ℝ)) = 4 * (k : ℝ) + 1 := by
  rw [Nat.cast_natAbs]
  push_cast
  rcases abs_cases (4 * (k : ℝ) + 1) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, cm2G_sin_quarter_int, mul_one]
  · rw [h, mul_neg, Real.sin_neg, cm2G_sin_quarter_int]
    ring

lemma cm2G_natAbs_sq_cast (k : ℤ) :
    ((((4 * k + 1).natAbs : ℕ) : ℝ)) ^ 2 = (4 * (k : ℝ) + 1) ^ 2 := by
  rw [Nat.cast_natAbs]
  push_cast
  exact sq_abs _

lemma cm2G_sin_quarter_even (m : ℕ) :
    Real.sin (2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ) = m * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

/-- The same series in terms of the sine kernel: the odd naturals are the values |4 k + 1|. -/
lemma cm2G_hasSum_theta1_sin {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) x / 2) := by
  have h := (HurwitzZeta.hasSum_nat_sinKernel (1 / 4) hx).div_const 2
  have hinj : Function.Injective (fun k : ℤ ↦ (4 * k + 1).natAbs) := by
    intro a b hab
    simp only at hab
    omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp]
    rw [cm2G_natAbs_sq_cast, ← cm2G_natAbs_mul_sin k]
    ring
  · intro n hn
    have hn2 : n % 2 = 0 := by
      by_contra hodd
      apply hn
      rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
      · exact ⟨(n / 4 : ℕ), by simp only; omega⟩
      · exact ⟨-((n / 4 : ℕ) : ℤ) - 1, by simp only; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [cm2G_sin_quarter_even, mul_zero, zero_mul, zero_div]

/-- The sine kernel at 1 / 4 in terms of the odd kernel at 1 / 4. -/
lemma cm2G_sinKernel_quarter {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) x =
      8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) := by
  have h := (cm2G_hasSum_theta1_sin hx).unique (cm2G_hasSum_theta1_odd hx)
  linarith

lemma cm2G_sq_rpow_half {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu]

lemma cm2G_sq_rpow_three_half {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3 := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu, ← Real.rpow_natCast u 3]
  congr 1
  norm_num

/-- The functional equation of the odd kernel at 1 / 4. -/
lemma cm2G_oddKernel_quarter_fe {v : ℝ} (hv : 0 < v) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (v ^ 2) =
      8 / v ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) ((4 / v) ^ 2) := by
  rw [HurwitzZeta.oddKernel_functional_equation, cm2G_sinKernel_quarter (by positivity),
    cm2G_sq_rpow_three_half hv.le]
  rw [show 16 * (1 / v ^ 2) = (4 / v) ^ 2 by field_simp; norm_num]
  ring

/-- The functional equation between the even kernel and the cosine kernel at 1 / 2. -/
lemma cm2G_evenKernel_half_fe {v : ℝ} (hv : 0 < v) :
    HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (v ^ 2) =
      1 / v * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) ((1 / v) ^ 2) := by
  rw [HurwitzZeta.evenKernel_functional_equation, cm2G_sq_rpow_half hv.le]
  rw [show 1 / v ^ 2 = (1 / v) ^ 2 by field_simp]

/-- The value of exp (2 pi i n / 2). -/
lemma cm2G_cexp_half (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (m : ℂ)) =
      (((if m % 2 = 0 then 1 else -1 : ℝ)) : ℂ) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (m : ℂ) =
    (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  by_cases h : m % 2 = 0
  · rw [if_pos h, Even.neg_one_zpow (Int.even_iff.mpr h)]
    norm_num
  · rw [if_neg h, Odd.neg_one_zpow (Int.odd_iff.mpr (by omega))]
    norm_num

/-- The cosine kernel at 1 / 2 as an alternating sum over the integers. -/
lemma cm2G_hasSum_cos {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℤ ↦ (if m % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * (m : ℝ) ^ 2 * x))
      (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) x) := by
  have h := HurwitzZeta.hasSum_int_cosKernel (1 / 2) hx
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun m ↦ ?_
  rw [cm2G_cexp_half, Complex.ofReal_mul]

-- Part 3: the four one-variable theta series.

/-- The terms of the series A, extended by zero to all integers. -/
noncomputable def cm2G_termA (t : ℝ) (a : ℤ) : ℝ :=
  if a % 4 = 1 then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * t / 8) else 0

/-- The terms of the series E, extended by zero to all integers. -/
noncomputable def cm2G_termE (t : ℝ) (a : ℤ) : ℝ :=
  if a % 4 = 1 then Real.exp (-Real.pi * (a : ℝ) ^ 2 * t / 8) else 0

/-- The terms of the series C, extended by zero to all integers. -/
noncomputable def cm2G_termC (t : ℝ) (b : ℤ) : ℝ :=
  if b % 8 = 0 then Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8)
  else if b % 8 = 4 then -Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8) else 0

/-- Half of the series D: the terms with b = 2 mod 8. -/
noncomputable def cm2G_termD1 (t : ℝ) (b : ℤ) : ℝ :=
  if b % 8 = 2 then -((b : ℝ) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8)) else 0

/-- The terms of the series D, extended by zero to all integers. -/
noncomputable def cm2G_termD (t : ℝ) (b : ℤ) : ℝ :=
  if b % 8 = 2 then -((b : ℝ) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8))
  else if b % 8 = 6 then (b : ℝ) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8) else 0

lemma cm2G_hasSum_termA {t : ℝ} (ht : 0 < t) :
    HasSum (cm2G_termA t) (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t)) := by
  have h := cm2G_hasSum_theta1_odd (x := t / 8) (by positivity)
  rw [show 16 * (t / 8) = 2 * t by ring] at h
  have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm2G_termA t) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro a ha
    have h4 : ¬ a % 4 = 1 := fun h4 ↦ ha ⟨a / 4, by simp only; omega⟩
    simp only [cm2G_termA, if_neg h4]
  · simp only [Function.comp, cm2G_termA]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm2G_hasSum_termE {t : ℝ} (ht : 0 < t) :
    HasSum (cm2G_termE t) (HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t)) := by
  have h := HurwitzZeta.hasSum_int_evenKernel (1 / 4) (t := 2 * t) (by positivity)
  have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm2G_termE t) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro a ha
    have h4 : ¬ a % 4 = 1 := fun h4 ↦ ha ⟨a / 4, by simp only; omega⟩
    simp only [cm2G_termE, if_neg h4]
  · simp only [Function.comp, cm2G_termE]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm2G_hasSum_termC {t : ℝ} (ht : 0 < t) :
    HasSum (cm2G_termC t) (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t)) := by
  have h := cm2G_hasSum_cos (x := 2 * t) (by positivity)
  have hinj : Function.Injective (fun m : ℤ ↦ 4 * m) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm2G_termC t) ?_).mp (h.congr_fun fun m ↦ ?_)
  · intro b hb
    have h0 : ¬ b % 8 = 0 := fun h0 ↦ hb ⟨b / 4, by simp only; omega⟩
    have h4 : ¬ b % 8 = 4 := fun h4 ↦ hb ⟨b / 4, by simp only; omega⟩
    simp only [cm2G_termC, if_neg h0, if_neg h4]
  · simp only [Function.comp, cm2G_termC]
    have e : -Real.pi * (((4 * m : ℤ)) : ℝ) ^ 2 * t / 8 = -Real.pi * (m : ℝ) ^ 2 * (2 * t) := by
      push_cast
      ring
    rw [e]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos (by omega), one_mul]
    · rw [if_neg hm, if_neg (by omega), if_pos (by omega)]
      ring

lemma cm2G_hasSum_termD1 {t : ℝ} (ht : 0 < t) :
    HasSum (cm2G_termD1 t)
      (-8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t)) := by
  have h := (HurwitzZeta.hasSum_int_oddKernel (1 / 4) (x := 8 * t) (by positivity)).mul_left (-8)
  have hinj : Function.Injective (fun k : ℤ ↦ 8 * k + 2) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm2G_termD1 t) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro b hb
    have h2 : ¬ b % 8 = 2 := fun h2 ↦ hb ⟨b / 8, by simp only; omega⟩
    simp only [cm2G_termD1, if_neg h2]
  · simp only [Function.comp, cm2G_termD1]
    rw [if_pos (by omega)]
    push_cast
    rw [show -Real.pi * (8 * (k : ℝ) + 2) ^ 2 * t / 8 =
      -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (8 * t) by ring]
    ring

lemma cm2G_termD_eq (t : ℝ) (b : ℤ) :
    cm2G_termD t b = cm2G_termD1 t b + cm2G_termD1 t (-b) := by
  unfold cm2G_termD cm2G_termD1
  by_cases h2 : b % 8 = 2
  · rw [if_pos h2, if_pos h2, if_neg (by omega), add_zero]
  · by_cases h6 : b % 8 = 6
    · rw [if_neg h2, if_pos h6, if_neg h2, if_pos (by omega)]
      push_cast
      ring_nf
    · rw [if_neg h2, if_neg h6, if_neg h2, if_neg (by omega), add_zero]

lemma cm2G_hasSum_termD {t : ℝ} (ht : 0 < t) :
    HasSum (cm2G_termD t)
      (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t)) := by
  have h := cm2G_hasSum_termD1 ht
  have h' := (Equiv.neg ℤ).hasSum_iff.mpr h
  have h2 := h.add h'
  rw [show -8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t) +
    -8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t) =
    -16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t) by ring] at h2
  refine h2.congr_fun fun b ↦ ?_
  rw [cm2G_termD_eq]
  rfl

/-- The even kernel at 1 / 2 in terms of the even kernel at 1 / 4: an odd integer is congruent
to 1 modulo 4 or is the opposite of such an integer. -/
lemma cm2G_evenKernel_half {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (t / 2) =
      2 * HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) := by
  have h1 := cm2G_hasSum_termE ht
  have h2 := h1.add ((Equiv.neg ℤ).hasSum_iff.mpr h1)
  have h3 := HurwitzZeta.hasSum_int_evenKernel (1 / 2) (t := t / 2) (by positivity)
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  have h4 : HasSum (fun a : ℤ ↦ cm2G_termE t a + cm2G_termE t (-a))
      (HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (t / 2)) := by
    refine (hinj.hasSum_iff (f := fun a : ℤ ↦ cm2G_termE t a + cm2G_termE t (-a)) ?_).mp
      (h3.congr_fun fun k ↦ ?_)
    · intro a ha
      have ha1 : ¬ a % 4 = 1 := fun h ↦ ha ⟨a / 2, by simp only; omega⟩
      have ha2 : ¬ (-a) % 4 = 1 := fun h ↦ ha ⟨a / 2, by simp only; omega⟩
      simp only [cm2G_termE, if_neg ha1, if_neg ha2, add_zero]
    · simp only [Function.comp, cm2G_termE]
      have e : -Real.pi * ((k : ℝ) + 1 / 2) ^ 2 * (t / 2) =
          -Real.pi * (((2 * k + 1 : ℤ)) : ℝ) ^ 2 * t / 8 := by
        push_cast
        ring
      have e' : -Real.pi * (((-(2 * k + 1) : ℤ)) : ℝ) ^ 2 * t / 8 =
          -Real.pi * (((2 * k + 1 : ℤ)) : ℝ) ^ 2 * t / 8 := by
        push_cast
        ring
      rw [e]
      by_cases hk : k % 2 = 0
      · rw [if_pos (by omega), if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos (by omega), zero_add, e']
  have h5 := h4.unique (h2.congr_fun fun a ↦ rfl)
  rw [h5]
  ring

-- Part 4: the theta series as a sum of two products.

lemma cm2G_term_eq (t : ℝ) {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    cm2G_termA t a * cm2G_termC t b + cm2G_termE t a * cm2G_termD t b =
      (cm2Weight a b : ℝ) * Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * t / 8) := by
  have hexp : Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * t / 8) =
      Real.exp (-Real.pi * (a : ℝ) ^ 2 * t / 8) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  unfold cm2G_termA cm2G_termC cm2G_termE cm2G_termD cm2Weight
  rw [if_pos ha, if_pos ha]
  split_ifs <;> first | omega | (push_cast; ring)

lemma cm2G_term_zero (t : ℝ) {a b : ℤ} (h : ¬ (a % 4 = 1 ∧ b % 2 = 0)) :
    cm2G_termA t a * cm2G_termC t b + cm2G_termE t a * cm2G_termD t b = 0 := by
  unfold cm2G_termA cm2G_termC cm2G_termE cm2G_termD
  by_cases ha : a % 4 = 1
  · have hb : ¬ b % 2 = 0 := fun hb ↦ h ⟨ha, hb⟩
    rw [if_neg (by omega : ¬ b % 8 = 0), if_neg (by omega : ¬ b % 8 = 4),
      if_neg (by omega : ¬ b % 8 = 2), if_neg (by omega : ¬ b % 8 = 6)]
    ring
  · rw [if_neg ha, if_neg ha]
    ring

lemma cm2G_hasSum_prod {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦
        cm2G_termA t x.1 * cm2G_termC t x.2 + cm2G_termE t x.1 * cm2G_termD t x.2)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t) +
        HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t))) :=
  ((cm2G_hasSum_termA ht).mul (cm2G_hasSum_termC ht)
    (summable_mul_of_summable_norm (cm2G_hasSum_termA ht).summable.norm
      (cm2G_hasSum_termC ht).summable.norm)).add
  ((cm2G_hasSum_termE ht).mul (cm2G_hasSum_termD ht)
    (summable_mul_of_summable_norm (cm2G_hasSum_termE ht).summable.norm
      (cm2G_hasSum_termD ht).summable.norm))

/-- The theta series is a sum of two products of one-variable theta series. -/
lemma cm2G_hasSum_theta {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n * t / 8))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t) +
        HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t))) := by
  have h := (cm2G_hasSum_prod ht).tsum_fiberwise (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n})
    (fun x : ℤ × ℤ ↦
      cm2G_termA t x.1 * cm2G_termC t x.2 + cm2G_termE t x.1 * cm2G_termD t x.2)]
  rw [tsum_eq_sum (s := cm2G_fiber n)]
  · rw [cm2G_coeff_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [cm2G_mem_fiber] at hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv.1
      rw [← h2]
      exact (cm2G_term_eq t hv.2.1 hv.2.2).symm
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv.1]
      exact Int.toNat_natCast n
  · intro v hv
    rw [cm2G_mem_fiber] at hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · rw [Set.indicator_of_mem hmem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have hsum : v.1 ^ 2 + v.2 ^ 2 = n := by
        have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
        omega
      exact cm2G_term_zero t fun h ↦ hv ⟨hsum, h.1, h.2⟩
    · rw [Set.indicator_of_notMem hmem]

theorem cm2G_summable_theta {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n * t / 8) :=
  (cm2G_hasSum_theta ht).summable

-- Part 5: the functional equation.

/-- The functional equation for the value of the theta series in terms of the kernels. -/
lemma cm2G_kernel_fe {t : ℝ} (ht : 0 < t) :
    4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) *
          HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t)) +
        HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) *
          (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * (1 / t))) =
      -(t ^ 2 * (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t) +
        HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
          (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t)))) := by
  obtain ⟨u, hu, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ^ 2 = t / 2 :=
    ⟨Real.sqrt (t / 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have ht2 : t = 2 * u ^ 2 := by linarith
  -- the odd kernel at 2 / t
  have e1 : HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      8 * u ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t) := by
    have h := cm2G_oddKernel_quarter_fe (v := 1 / u) (by positivity)
    rw [show (1 / u) ^ 2 = 2 * (1 / t) by rw [ht2]; field_simp,
      show (4 / (1 / u)) ^ 2 = 8 * t by rw [ht2]; field_simp; ring] at h
    rw [h]
    field_simp
  -- the odd kernel at 8 / t
  have e4 : HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * (1 / t)) =
      u ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) := by
    have h := cm2G_oddKernel_quarter_fe (v := 2 / u) (by positivity)
    rw [show (2 / u) ^ 2 = 8 * (1 / t) by rw [ht2]; field_simp; ring,
      show (4 / (2 / u)) ^ 2 = 2 * t by rw [ht2]; field_simp; ring] at h
    rw [h]
    field_simp
    norm_num
  -- the cosine kernel at 2 / t
  have e2 : HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      2 * u * HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) := by
    have h := cm2G_evenKernel_half_fe hu
    rw [show (1 / u) ^ 2 = 2 * (1 / t) by rw [ht2]; field_simp, hu2,
      cm2G_evenKernel_half ht] at h
    rw [show HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      u * (1 / u * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t))) by
        field_simp, ← h]
    ring
  -- the even kernel at 2 / t
  have e3 : HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      u * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t) := by
    have h := cm2G_evenKernel_half_fe (v := 1 / (2 * u)) (by positivity)
    rw [show (1 / (2 * u)) ^ 2 = 1 / t / 2 by rw [ht2]; field_simp,
      show (1 / (1 / (2 * u))) ^ 2 = 2 * t by rw [ht2]; field_simp,
      cm2G_evenKernel_half (t := 1 / t) (by positivity)] at h
    have h' : HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
        1 / (1 / (2 * u)) * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t) / 2 := by
      linarith
    rw [h']
    field_simp
  rw [e1, e2, e3, e4, ht2]
  ring

theorem theta2_functional_equation {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n / (8 * t))) =
      -(t ^ 2 * ∑' n : ℕ, (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n * t / 8)) := by
  have h1 := (cm2G_hasSum_theta (t := 1 / t) (by positivity)).tsum_eq
  have h2 := (cm2G_hasSum_theta ht).tsum_eq
  have h3 : (∑' n : ℕ, (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n / (8 * t))) =
      ∑' n : ℕ, (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n * (1 / t) / 8) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    field_simp
  rw [h3, h1, h2]
  exact cm2G_kernel_fe ht

end OMACM2

end cm2G_piece

section cm2H_piece

namespace OMACM2

-- Package H2: Hecke's argument with root number `-1`. Write
-- `g t = ∑ c n * exp (-π n t / 8)` for `t > 0`. The Mellin transform `Λ` of `g` is entire
-- because of the functional equation `g (1 / t) = -t ^ 2 * g t` (`WeakFEPair` with `f = g`,
-- weight `2`, root number `-1`, no constant terms), and it equals
-- `Γ(s) (π / 8) ^ (-s) * ∑ c n / n ^ s` wherever the Dirichlet series converges absolutely
-- (termwise integration). The functional equation `Λ (2 - s) = -Λ s` gives `Λ 1 = 0`, the
-- derivative of `Λ` at `1` is the integral of `g t * log t` over `(0, ∞)`, and the substitution
-- `t ↦ 1 / t` shows that this is twice the integral over `(1, ∞)`, which is positive.
-- All names are fully qualified: no namespace is opened and nothing is defined.

/-- A summable majorant for the terms of the theta series on `[a, ∞)`, `a > 0`. -/
lemma cm2H_summable_major {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 8) * n)) := by
  have h : 0 < Real.pi * a / 8 := by positivity
  exact (Real.summable_pow_mul_exp_neg_nat_mul 1 h).mul_left 3

/-- Termwise bound for `t ≥ a`. -/
lemma cm2H_norm_term_le {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {a t : ℝ} (hat : a ≤ t)
    (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t / 8)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 8) * n)) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-Real.pi * n * t / 8) ≤ Real.exp (-(Real.pi * a / 8) * n) := by
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    nlinarith [mul_nonneg (mul_nonneg hpi.le h0) (sub_nonneg.mpr hat)]
  calc |c n| * Real.exp (-Real.pi * n * t / 8)
      ≤ (3 * n) * Real.exp (-(Real.pi * a / 8) * n) := by
        gcongr
        exact hbound n
    _ = 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 8) * n)) := by ring

/-- The theta series converges for every `t > 0`. -/
lemma cm2H_summable_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => c n * Real.exp (-Real.pi * n * t / 8) :=
  Summable.of_norm_bounded (cm2H_summable_major ht) (cm2H_norm_term_le hbound le_rfl)

/-- The theta series is continuous on the positive reals (Weierstrass test on `(x / 2, ∞)`). -/
lemma cm2H_continuousOn_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8))
      (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hmem : Set.Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (by linarith)
  have hc : ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8))
      (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (cm2H_summable_major (half_pos hx0)) ?_
    · fun_prop
    · intro n t ht
      exact cm2H_norm_term_le hbound (le_of_lt ht) n
  exact (hc.continuousAt hmem).continuousWithinAt

/-- Termwise bound for `t ≥ 1`, exhibiting the exponential decay in `t`: for `n ≥ 1` and
`t ≥ 1` one has `n / 2 + t / 2 ≤ n * t`, and the term with `n = 0` vanishes. -/
lemma cm2H_norm_term_le_exp {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 1 ≤ t)
    (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t / 8)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2) / 8) * n)) *
        Real.exp (-(Real.pi / 16) * t) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : |c 0| ≤ 0 := by simpa using hbound 0
    have h1 : |c 0| = 0 := le_antisymm h0 (abs_nonneg _)
    simp [h1]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-Real.pi * n * t / 8) ≤
        Real.exp (-(Real.pi * (1 / 2) / 8) * n) * Real.exp (-(Real.pi / 16) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpi := Real.pi_pos
      have key : (n : ℝ) / 2 + t / 2 ≤ n * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key hpi.le]
    calc |c n| * Real.exp (-Real.pi * n * t / 8)
        ≤ (3 * n) * (Real.exp (-(Real.pi * (1 / 2) / 8) * n) * Real.exp (-(Real.pi / 16) * t)) := by
          gcongr
          exact hbound n
      _ = _ := by ring

/-- Exponential decay of the theta series at infinity. -/
lemma cm2H_theta_bound {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)‖ ≤ C * Real.exp (-(Real.pi / 16) * t) := by
  refine ⟨∑' n : ℕ, 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2) / 8) * n)), fun t ht => ?_⟩
  have hs := (cm2H_summable_major (a := 1 / 2) (by norm_num)).hasSum.mul_right
    (Real.exp (-(Real.pi / 16) * t))
  exact tsum_of_norm_bounded hs (cm2H_norm_term_le_exp hbound ht)

/-- The theta series decays faster than any power at infinity. -/
lemma cm2H_theta_isBigO {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ))
      (fun t : ℝ => t ^ r) := by
  obtain ⟨C, hC⟩ := cm2H_theta_bound hbound
  have h1 : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ))
      (fun t : ℝ => Real.exp (-(Real.pi / 16) * t)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC t ht
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

/-- The functional equation `θ (1 / x) = -(x ^ 2 * θ x)`. -/
lemma cm2H_theta_fe {c : ℕ → ℝ}
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (8 * t))) =
      -(t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8))) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, c n * Real.exp (-Real.pi * n * (1 / x) / 8)) =
      -(x ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * x / 8)) := by
  rw [← hFE x hx]
  refine tsum_congr fun n => ?_
  congr 2
  field_simp

/-- Hecke, root number `-1`: a continuous function on the positive reals with rapid decay at
infinity and an odd weight two functional equation has an entire, everywhere convergent Mellin
transform, which vanishes at `1` and whose derivative at `1` is the Mellin transform of
`log t • F t` at `1`. -/
lemma cm2H_mellin_of_fe_odd {F : ℝ → ℂ} (hcont : ContinuousOn F (Set.Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → F (1 / x) = -(((x ^ (2 : ℝ) : ℝ) : ℂ) * F x))
    (htop : ∀ r : ℝ, Asymptotics.IsBigO Filter.atTop F (fun x : ℝ => x ^ r)) :
    Differentiable ℂ (mellin F) ∧ (∀ s : ℂ, MellinConvergent F s) ∧ mellin F 1 = 0 ∧
      MellinConvergent (fun t : ℝ => Real.log t • F t) 1 ∧
      HasDerivAt (mellin F) (mellin (fun t : ℝ => Real.log t • F t) 1) 1 := by
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := -1
      f₀ := 0
      g₀ := 0
      hf_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hg_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hk := two_pos
      hε := neg_ne_zero.mpr one_ne_zero
      h_feq := fun x hx => by simpa using hfe x hx
      hf_top := fun r => by simpa using htop r
      hg_top := fun r => by simpa using htop r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hΛ : P.Λ = mellin F := hP.Λ_eq
  have hΛ' : P.symm.Λ = mellin F := hP.symm_Λ_eq
  have hd := mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0) (s := 1) P.hf_int
    (hP.hf_top (-2)) (by simp) (hP.hf_zero (-0)) (by simp)
  refine ⟨?_, fun s => ?_, ?_, hd.1, hd.2⟩
  · have h := hP.differentiable_Λ
    rw [hΛ] at h
    exact h
  · exact (hP.hasMellin s).1
  · have h : mellin F (((2 : ℝ) : ℂ) - 1) = (-1 : ℂ) • mellin F 1 := by
      have h' := P.functional_equation 1
      rw [hΛ, hΛ'] at h'
      exact h'
    have h2 : ((2 : ℝ) : ℂ) - 1 = 1 := by norm_num
    rw [h2, neg_one_smul] at h
    linear_combination (1 / 2 : ℂ) * h

/-- The Mellin transform of the theta series is entire and everywhere convergent, it vanishes
at `1`, and its derivative at `1` is the Mellin transform of `log t • θ t` at `1`. -/
lemma cm2H_mellin_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (8 * t))) =
      -(t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8))) :
    Differentiable ℂ
        (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ))) ∧
      (∀ s : ℂ, MellinConvergent
        (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) s) ∧
      mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) 1 = 0 ∧
      MellinConvergent (fun t : ℝ => Real.log t •
        ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) 1 ∧
      HasDerivAt
        (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)))
        (mellin (fun t : ℝ => Real.log t •
          ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) 1) 1 :=
  cm2H_mellin_of_fe_odd
    (F := fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (cm2H_continuousOn_theta hbound))
    (fun x hx => by
      rw [cm2H_theta_fe hFE hx, Real.rpow_two, Complex.ofReal_neg, Complex.ofReal_mul])
    (cm2H_theta_isBigO hbound)

/-- For `Re s > 0` and an absolutely convergent Dirichlet series, the Mellin transform of the
theta series is the Dirichlet series times `Γ(s) (π / 8) ^ (-s)` (termwise integration). -/
lemma cm2H_mellin_theta_eq {c : ℕ → ℝ} (hc0 : c 0 = 0) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) s =
      Complex.Gamma s * ((Real.pi / 8 : ℝ) : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hpi8 : (0 : ℝ) < Real.pi / 8 := by positivity
  have hpi8c : ((Real.pi / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi8.ne'
  -- the Mellin transform as a sum
  have hmel : HasSum (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((Real.pi / 8 * n : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin (a := fun n : ℕ => (c n : ℂ)) (p := fun n : ℕ => Real.pi / 8 * n)
      (fun n => ?_) hs (fun t ht => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · left
        simp [hc0]
      · right
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
    · have h := Complex.hasSum_ofReal.mpr (cm2H_summable_theta hbound (Set.mem_Ioi.mp ht)).hasSum
      have hfun : (fun n : ℕ => ((c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) =
          fun n : ℕ => (c n : ℂ) * ((Real.exp (-(Real.pi / 8 * n) * t) : ℝ) : ℂ) := by
        funext n
        rw [Complex.ofReal_mul]
        congr 3
        ring
      rw [hfun] at h
      exact h
    · have h2 := hsum.norm.mul_left ((Real.pi / 8) ^ (-s.re))
      refine h2.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hc0]
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn0 _
        have h2 : (0 : ℝ) < (Real.pi / 8) ^ s.re := Real.rpow_pos_of_pos hpi8 _
        rw [if_neg hn.ne', Real.mul_rpow hpi8.le (Nat.cast_nonneg n), Real.rpow_neg hpi8.le]
        field_simp
  -- the Dirichlet series
  have hL : HasSum (fun n : ℕ => Complex.Gamma s * ((Real.pi / 8 : ℝ) : ℂ) ^ (-s) *
      LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n)
      (Complex.Gamma s * ((Real.pi / 8 : ℝ) : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s) :=
    hsum.hasSum.mul_left _
  have hfun : (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((Real.pi / 8 * n : ℝ) : ℂ) ^ s) =
      fun n : ℕ => Complex.Gamma s * ((Real.pi / 8 : ℝ) : ℂ) ^ (-s) *
        LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 : ((n : ℕ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      have h2 : ((Real.pi / 8 : ℝ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hpi8c h.1
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hpi8.le (Nat.cast_nonneg n), Complex.cpow_neg,
        Complex.ofReal_natCast]
      field_simp
  rw [hfun] at hmel
  exact hmel.unique hL

/-- The substitution `t ↦ 1 / t`: if `G (1 / x) = x ^ 2 * G x` for `x > 0`, then the integrals of
`G` over `(0, 1)` and over `(1, ∞)` agree, so that the integral over `(0, ∞)` is twice the
integral over `(1, ∞)`. -/
lemma cm2H_integral_Ioi_eq_two_mul {G : ℝ → ℝ}
    (hG : MeasureTheory.IntegrableOn G (Set.Ioi 0))
    (hsym : ∀ x : ℝ, 0 < x → G (1 / x) = x ^ 2 * G x) :
    ∫ t in Set.Ioi (0 : ℝ), G t = 2 * ∫ t in Set.Ioi (1 : ℝ), G t := by
  have hsub := MeasureTheory.integral_comp_rpow_Ioi ((Set.Ioi (1 : ℝ)).indicator G)
    (p := -1) (by norm_num)
  have hR : ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator G y =
      ∫ y in Set.Ioi (1 : ℝ), G y := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hL : ∫ x in Set.Ioi (0 : ℝ),
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioi (1 : ℝ)).indicator G (x ^ (-1 : ℝ)) =
        ∫ x in Set.Ioc (0 : ℝ) 1, G x := by
    have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, G x =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator G x := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hpow : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
    show (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioi (1 : ℝ)).indicator G (x ^ (-1 : ℝ)) =
      (Set.Ioo (0 : ℝ) 1).indicator G x
    rw [hinv, hpow, abs_neg, abs_one, one_mul, smul_eq_mul]
    by_cases hx1 : x < 1
    · have h1x : (1 : ℝ) < 1 / x := by
        rw [lt_div_iff₀ hx0]
        linarith
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1x),
        Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx0, hx1⟩), hsym x hx0]
      field_simp
    · have h1x : 1 / x ≤ 1 := by
        rw [div_le_iff₀ hx0]
        linarith
      rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr h1x),
        Set.indicator_of_notMem (fun h => hx1 h.2), mul_zero]
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), G t =
      (∫ t in Set.Ioc (0 : ℝ) 1, G t) + ∫ t in Set.Ioi (1 : ℝ), G t := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG.mono_set Set.Ioc_subset_Ioi_self) (hG.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit, ← hL, hsub, hR]
  ring

/-- The derivative at `1` of the Mellin transform of the theta series is twice the integral of
`θ t * log t` over `(1, ∞)`. -/
lemma cm2H_mellin_log_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (8 * t))) =
      -(t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8))) :
    mellin (fun t : ℝ => Real.log t •
        ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) 1 =
      ((2 * ∫ t in Set.Ioi (1 : ℝ),
        (∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t : ℝ) : ℂ) := by
  have hconv := (cm2H_mellin_theta hbound hFE).2.2.2.1
  have hfun : (fun t : ℝ => ((t : ℂ) ^ ((1 : ℂ) - 1)) • (Real.log t •
      ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ))) =
        fun t : ℝ =>
          (((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t : ℝ) : ℂ) := by
    funext t
    rw [sub_self, Complex.cpow_zero, one_smul, Complex.real_smul, Complex.ofReal_mul, mul_comm]
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t : ℝ) : ℂ)) (Set.Ioi 0) := by
    unfold MellinConvergent at hconv
    rw [hfun] at hconv
    exact hconv
  have hintR : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t) (Set.Ioi 0) := by
    have h := hint.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  have hmel : mellin (fun t : ℝ => Real.log t •
      ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) 1 =
        ((∫ t in Set.Ioi (0 : ℝ),
          (∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t : ℝ) : ℂ) := by
    unfold mellin
    rw [hfun]
    exact integral_ofReal
  rw [hmel, cm2H_integral_Ioi_eq_two_mul hintR (fun x hx => ?_)]
  show (∑' n : ℕ, c n * Real.exp (-Real.pi * n * (1 / x) / 8)) * Real.log (1 / x) =
    x ^ 2 * ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * x / 8)) * Real.log x)
  rw [cm2H_theta_fe hFE hx, one_div, Real.log_inv]
  ring

/-- A product `Λ * M` of entire functions with `Λ 1 = 0`, `Λ' 1 ≠ 0` and `M 1 ≠ 0` has a zero of
order exactly `1` at `1`. -/
lemma cm2H_order_one {Λ M : ℂ → ℂ} {Λ' : ℂ} (hΛ : Differentiable ℂ Λ) (hM : Differentiable ℂ M)
    (h0 : Λ 1 = 0) (hd : HasDerivAt Λ Λ' 1) (hΛ' : Λ' ≠ 0) (hM1 : M 1 ≠ 0) :
    meromorphicOrderAt (fun s : ℂ => Λ s * M s) 1 = 1 := by
  have han : AnalyticAt ℂ (fun s : ℂ => Λ s * M s) 1 := (hΛ.mul hM).analyticAt 1
  have hLd : HasDerivAt (fun s : ℂ => Λ s * M s) (Λ' * M 1 + Λ 1 * deriv M 1) 1 :=
    hd.mul (hM 1).hasDerivAt
  have hne : deriv (fun s : ℂ => Λ s * M s) 1 ≠ 0 := by
    rw [hLd.deriv, h0, zero_mul, add_zero]
    exact mul_ne_zero hΛ' hM1
  have h1 : (fun s : ℂ => Λ s * M s) 1 = 0 := by
    show Λ 1 * M 1 = 0
    rw [h0, zero_mul]
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h1 hne]
  rfl

/-- **Hecke's argument, root number `-1`.** If the theta-type series
`g t = ∑ c n * exp (-π n t / 8)` satisfies `g (1 / t) = -(t ^ 2 * g t)` and the integral of
`g t * log t` over `(1, ∞)` is positive, then the Dirichlet series `∑ c n / n ^ s` extends to an
entire function `L` with a zero of order exactly `1` at `s = 1`. Here
`L s = Λ s * ((π / 8) ^ s / Γ s)`, where `Λ` is the Mellin transform of `g`. -/
theorem exists_entire_of_theta_fe_odd (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (8 * t))) =
      -(t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)))
    (hpos : 0 < ∫ t in Set.Ioi (1 : ℝ),
      (∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n : ℕ ↦ (c n : ℂ)) s) ∧
      meromorphicOrderAt L 1 = 1 := by
  have hpi8 : (0 : ℝ) < Real.pi / 8 := by positivity
  have hpi8c : ((Real.pi / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi8.ne'
  obtain ⟨hdiff, -, hone, -, hderiv⟩ := cm2H_mellin_theta hbound hFE
  have hMdiff : Differentiable ℂ
      (fun s : ℂ => ((Real.pi / 8 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹) :=
    (differentiable_id.const_cpow (Or.inl hpi8c)).mul Complex.differentiable_one_div_Gamma
  refine ⟨fun s =>
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) s *
      (((Real.pi / 8 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹), ?_, ?_, ?_⟩
  · -- `L` is entire
    exact hdiff.mul hMdiff
  · -- `L` is the Dirichlet series on the half-plane of absolute convergence
    intro s hs
    have hs0 : 0 < s.re := by linarith
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hpow : ((Real.pi / 8 : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hpi8c h.1
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8) : ℝ) : ℂ)) s *
      (((Real.pi / 8 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹) = _
    rw [cm2H_mellin_theta_eq hc0 hbound hs0 (hsum s hs), Complex.cpow_neg]
    field_simp
  · -- the zero at `1` is simple
    refine cm2H_order_one hdiff hMdiff hone hderiv ?_ ?_
    · rw [cm2H_mellin_log_theta hbound hFE]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    · show ((Real.pi / 8 : ℝ) : ℂ) ^ (1 : ℂ) * (Complex.Gamma 1)⁻¹ ≠ 0
      rw [Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
      exact hpi8c

end OMACM2

end cm2H_piece

section cm2Ia_piece

namespace OMACM2

-- Package I2a: integrating a theta series against the logarithm term by term.
-- For `a > 0` the function `exp (-a * t) * (t - 1)` has the antiderivative
-- `-(exp (-a * t) * ((t - 1) / a + 1 / a ^ 2))`, so its integral over `(1, ∞)` is
-- `exp (-a) / a ^ 2`. Since `0 ≤ log t ≤ t - 1` for `t ≥ 1`, this dominates
-- `∫ exp (-a * t) * log t`, and the bound `|c n| ≤ 3 * n` makes the series of the integrals of
-- the norms of the terms summable, which allows the exchange of sum and integral.
-- All names are fully qualified: no namespace is opened and nothing is defined.

/-- An antiderivative of `exp (-a * t) * (t - 1)`. -/
lemma cm2Ia_hasDerivAt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.exp (-a * t) * ((t - 1) / a + 1 / a ^ 2)))
      (Real.exp (-a * x) * (x - 1)) x := by
  have ha' : a ≠ 0 := ha.ne'
  have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) x := hasDerivAt_const_mul (-a)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x := h1.exp
  have h3 : HasDerivAt (fun t : ℝ => (t - 1) / a + 1 / a ^ 2) (1 / a) x :=
    (((hasDerivAt_id x).sub_const 1).div_const a).add_const (1 / a ^ 2)
  have h4 : HasDerivAt (fun t : ℝ => -(Real.exp (-a * t) * ((t - 1) / a + 1 / a ^ 2)))
      (-(Real.exp (-a * x) * (-a) * ((x - 1) / a + 1 / a ^ 2) + Real.exp (-a * x) * (1 / a))) x :=
    (h2.mul h3).neg
  refine h4.congr_deriv ?_
  field_simp
  ring

/-- The antiderivative tends to `0` at infinity. -/
lemma cm2Ia_tendsto {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => -(Real.exp (-a * t) * ((t - 1) / a + 1 / a ^ 2)))
      Filter.atTop (nhds 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h := ((h1.const_mul (1 / a)).add (h0.const_mul (1 / a ^ 2 - 1 / a))).neg
  have e : -(1 / a * (0 : ℝ) + (1 / a ^ 2 - 1 / a) * 0) = 0 := by ring
  rw [e] at h
  refine h.congr fun t => ?_
  simp only [Real.rpow_one, Real.rpow_zero]
  ring

/-- The majorant `exp (-a * t) * (t - 1)` is integrable on `(1, ∞)`. -/
lemma cm2Ia_integrableOn_major {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t) * (t - 1)) (Set.Ioi 1) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun x _ => cm2Ia_hasDerivAt ha x)
    (fun _ hx => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_of_lt hx)))
    (cm2Ia_tendsto ha)

/-- The integral of the majorant: `∫_1^∞ exp (-a * t) * (t - 1) dt = exp (-a) / a ^ 2`. -/
lemma cm2Ia_integral_major {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * (t - 1) = Real.exp (-a) / a ^ 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ => cm2Ia_hasDerivAt ha x)
    (fun _ hx => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_of_lt hx)))
    (cm2Ia_tendsto ha)
  have e : -a * 1 = -a := by ring
  rw [h, e]
  ring

/-- For `t > 1`: `exp (-a * t) * log t ≤ exp (-a * t) * (t - 1)`. -/
lemma cm2Ia_exp_mul_log_le (a : ℝ) {t : ℝ} (ht : 1 < t) :
    Real.exp (-a * t) * Real.log t ≤ Real.exp (-a * t) * (t - 1) :=
  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith)) (Real.exp_pos _).le

/-- For `t > 1`: `0 ≤ exp (-a * t) * log t`. -/
lemma cm2Ia_exp_mul_log_nonneg (a : ℝ) {t : ℝ} (ht : 1 < t) :
    0 ≤ Real.exp (-a * t) * Real.log t :=
  mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ht.le)

/-- The function `exp (-a * t) * log t` is integrable on `(1, ∞)` for `a > 0`. -/
lemma cm2Ia_integrableOn_exp_log {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t) * Real.log t) (Set.Ioi 1) := by
  refine MeasureTheory.Integrable.mono' (cm2Ia_integrableOn_major ha) ?_ ?_
  · have hm : Measurable fun t : ℝ => Real.exp (-a * t) * Real.log t :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul Real.measurable_log
    exact hm.aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_of_nonneg (cm2Ia_exp_mul_log_nonneg a ht)]
    exact cm2Ia_exp_mul_log_le a ht

/-- The bound `∫_1^∞ exp (-a * t) * log t dt ≤ exp (-a) / a ^ 2` for `a > 0`. -/
lemma cm2Ia_integral_exp_log_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t ≤ Real.exp (-a) / a ^ 2 := by
  rw [← cm2Ia_integral_major ha]
  exact MeasureTheory.setIntegral_mono_on (cm2Ia_integrableOn_exp_log ha)
    (cm2Ia_integrableOn_major ha) measurableSet_Ioi fun t ht => cm2Ia_exp_mul_log_le a ht

/-- A lower bound: `log T * (exp (-a * T) / a) ≤ ∫_1^∞ exp (-a * t) * log t dt` for `a > 0` and
`T ≥ 1` (on `(T, ∞)` one has `log T ≤ log t`, and the integrand is nonnegative on `(1, T]`). -/
lemma cm2Ia_integral_exp_log_ge {a : ℝ} (ha : 0 < a) {T : ℝ} (hT : 1 ≤ T) :
    Real.log T * (Real.exp (-a * T) / a) ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t := by
  have ha' : a ≠ 0 := ha.ne'
  have hint := cm2Ia_integrableOn_exp_log ha
  have hsub : Set.Ioi T ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi hT
  have h1 : ∫ t in Set.Ioi T, Real.exp (-a * t) * Real.log t ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ hsub.eventuallyLE
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun t ht => cm2Ia_exp_mul_log_nonneg a ht
  have h2 : ∫ t in Set.Ioi T, Real.exp (-a * t) * Real.log T =
      Real.log T * (Real.exp (-a * T) / a) := by
    rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) T]
    field_simp
  have h3 : ∫ t in Set.Ioi T, Real.exp (-a * t) * Real.log T ≤
      ∫ t in Set.Ioi T, Real.exp (-a * t) * Real.log t := by
    refine MeasureTheory.setIntegral_mono_on ((exp_neg_integrableOn_Ioi T ha).mul_const _)
      (hint.mono_set hsub) measurableSet_Ioi fun t ht => ?_
    have ht' : T < t := ht
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ht'.le) (Real.exp_pos _).le
  linarith

/-- Rewriting the exponent of the theta series. -/
lemma cm2Ia_exp_eq (n : ℕ) (t : ℝ) :
    Real.exp (-Real.pi * n * t / 8) = Real.exp (-(Real.pi * n / 8) * t) := by
  congr 1
  ring

/-- The integrals `J n = ∫_1^∞ exp (-π n t / 8) * log t dt` are nonnegative
(for `n = 0` the function is not integrable and the integral is `0` by convention). -/
theorem cm2Ia_J_nonneg (n : ℕ) :
    0 ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (le_of_lt ht))

/-- The function `exp (-π n t / 8) * log t` is integrable on `(1, ∞)` for `n ≥ 1`. -/
lemma cm2Ia_J_integrableOn {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * n * t / 8) * Real.log t)
      (Set.Ioi 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < Real.pi * n / 8 := by positivity
  have h := cm2Ia_integrableOn_exp_log ha
  simp only [← cm2Ia_exp_eq] at h
  exact h

/-- The bound `J n ≤ exp (-π n / 8) / (π n / 8) ^ 2` for `n ≥ 1`. -/
theorem cm2Ia_J_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t) ≤
      Real.exp (-Real.pi * n / 8) / (Real.pi * n / 8) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < Real.pi * n / 8 := by positivity
  have h := cm2Ia_integral_exp_log_le ha
  have e : -(Real.pi * n / 8) = -Real.pi * n / 8 := by ring
  simp only [← cm2Ia_exp_eq] at h
  rw [e] at h
  exact h

/-- A lower bound for `J n`, `n ≥ 1`: `log T * (exp (-π n T / 8) / (π n / 8)) ≤ J n` for every
`T ≥ 1`. -/
lemma cm2Ia_J_ge {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 1 ≤ T) :
    Real.log T * (Real.exp (-Real.pi * n * T / 8) / (Real.pi * n / 8)) ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < Real.pi * n / 8 := by positivity
  have h := cm2Ia_integral_exp_log_ge ha hT
  simp only [← cm2Ia_exp_eq] at h
  exact h

/-- The bound `|c n| ≤ 3 * n` forces `c 0 = 0`. -/
lemma cm2Ia_c_zero {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) : c 0 = 0 := by
  have h0 : |c 0| ≤ 0 := by
    have h := hbound 0
    rwa [Nat.cast_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

/-- Each term of the series is integrable on `(1, ∞)`. -/
lemma cm2Ia_integrable_term {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => c n * Real.exp (-Real.pi * n * t / 8) * Real.log t)
      (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun t : ℝ => c 0 * Real.exp (-Real.pi * ((0 : ℕ) : ℝ) * t / 8) * Real.log t) =
        fun _ : ℝ => (0 : ℝ) := by
      funext t
      rw [cm2Ia_c_zero hbound, zero_mul, zero_mul]
    rw [e]
    exact MeasureTheory.integrable_zero ℝ ℝ _
  · have h := (cm2Ia_J_integrableOn hn).const_mul (c n)
    simp only [← mul_assoc] at h
    exact h

/-- The integral of the norm of a term. -/
lemma cm2Ia_integral_norm_term (c : ℕ → ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-Real.pi * n * t / 8) * Real.log t‖ =
      |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht1 : (1 : ℝ) < t := ht
  have h0 : 0 ≤ Real.exp (-Real.pi * n * t / 8) * Real.log t :=
    mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ht1.le)
  show ‖c n * Real.exp (-Real.pi * n * t / 8) * Real.log t‖ =
    |c n| * (Real.exp (-Real.pi * n * t / 8) * Real.log t)
  rw [mul_assoc, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]

/-- A geometric majorant for `|c n| * J n`. -/
lemma cm2Ia_abs_mul_J_le {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t ≤
      192 / Real.pi ^ 2 * Real.exp (-(Real.pi / 8) * n) := by
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : |c 0| = 0 := abs_eq_zero.mpr (cm2Ia_c_zero hbound)
    rw [h0, zero_mul]
    positivity
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hJ := cm2Ia_J_le hn
    have hJ0 := cm2Ia_J_nonneg n
    calc |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t
        ≤ (3 * n) * (Real.exp (-Real.pi * n / 8) / (Real.pi * n / 8) ^ 2) :=
          mul_le_mul (hbound n) hJ hJ0 (by positivity)
      _ = 192 / Real.pi ^ 2 * Real.exp (-(Real.pi / 8) * n) / n := by
          have e : -Real.pi * n / 8 = -(Real.pi / 8) * n := by ring
          rw [e]
          field_simp
          ring
      _ ≤ 192 / Real.pi ^ 2 * Real.exp (-(Real.pi / 8) * n) :=
          div_le_self (by positivity) hn1

/-- The geometric majorant is summable. -/
lemma cm2Ia_summable_major :
    Summable fun n : ℕ => 192 / Real.pi ^ 2 * Real.exp (-(Real.pi / 8) * n) := by
  have h : 0 < Real.pi / 8 := by positivity
  have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 0 h).mul_left (192 / Real.pi ^ 2)
  simp only [pow_zero, one_mul] at h2
  exact h2

/-- The series `∑ |c n| * J n` converges. -/
lemma cm2Ia_summable_abs {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    Summable fun n : ℕ =>
      |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (cm2Ia_J_nonneg n))
    (cm2Ia_abs_mul_J_le hbound) cm2Ia_summable_major

/-- The series `∑ c n * J n` converges (absolutely). -/
theorem cm2Ia_summable (c : ℕ → ℝ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    Summable fun n : ℕ ↦
      c n * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t := by
  refine Summable.of_norm ?_
  refine (cm2Ia_summable_abs hbound).congr fun n => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (cm2Ia_J_nonneg n)]

/-- **Termwise integration of the theta series against the logarithm.** -/
theorem integral_theta_log_eq_tsum (c : ℕ → ℝ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    (∫ t in Set.Ioi (1 : ℝ), (∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 8)) * Real.log t) =
      ∑' n : ℕ, c n * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t := by
  have hsum : Summable fun n : ℕ =>
      ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-Real.pi * n * t / 8) * Real.log t‖ := by
    simp only [cm2Ia_integral_norm_term]
    exact cm2Ia_summable_abs hbound
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (cm2Ia_integrable_term hbound) hsum
  simp only [_root_.tsum_mul_right] at h
  rw [← h]
  refine tsum_congr fun n => ?_
  rw [← MeasureTheory.integral_const_mul]
  simp only [mul_assoc]

end OMACM2

end cm2Ia_piece

section cm2Ib_piece

namespace OMACM2




/-! ### I2b: the derivative at 1 is positive (explicit estimate)

Write `κ = π / 8`, `x = exp (-κ)` and `J n = ∫ t in (1, ∞), exp (-κ n t) * log t`.
The claim is `0 < ∑ cm2Coeff n * J n`. The proof:

* `cm2Coeff n` for `n ≤ 17` is `1, -4, -3, -4, -2` at `n = 1, 5, 9, 13, 17` and `0` otherwise
  (`cm2Ib_coeff_table`);
* `0 ≤ J n ≤ x ^ n / (κ n) ^ 2` for `1 ≤ n`, because `0 ≤ log t ≤ t - 1` on `(1, ∞)` and
  `∫ t in (1, ∞), exp (-a t) * (t - 1) = exp (-a) / a ^ 2` (`cm2Ib_J_le`);
* `x ^ 3 * log 2 + x ^ 4 * log 3 ≤ J 1`, from the pieces `(2, 3]` and `(3, 4]` of the integral
  (`cm2Ib_integral_exp_mul_log_ge`);
* `0.606 ≤ x ≤ 0.681` and `0.154 ≤ κ ^ 2`, so `0.288 ≤ J 1`, `J 5 ≤ 0.0381`, `J 9 ≤ 0.00253`,
  `J 13 ≤ 0.000261`, `J 17 ≤ 0.000033`;
* `|cm2Coeff n * J n| ≤ (3 / κ ^ 2) * x ^ n / n` for `1 ≤ n`, by the given bound
  `|cm2Coeff n| ≤ 3 * n`, so the series converges absolutely and the terms with `18 ≤ n`
  add up to at least `-(3 / κ ^ 2) * (x ^ 18 / 18) / (1 - x) ≥ -0.0034`;
* `0.288 - 4 * 0.0381 - 3 * 0.00253 - 4 * 0.000261 - 2 * 0.000033 - 0.0034 > 0.12`.

The names of all auxiliary declarations start with `cm2Ib_`. -/

/-! #### Part 1: the coefficients `cm2Coeff n` for `n ≤ 17` -/

/-- The finite set of pairs over which `cm2Coeff n` sums. -/
noncomputable def cm2Ib_fiber (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)

lemma cm2Ib_coeff_eq (n : ℕ) : cm2Coeff n = ∑ v ∈ cm2Ib_fiber n, cm2Weight v.1 v.2 := rfl

/-- The box condition in the definition of the fiber is automatic. -/
lemma cm2Ib_mem_fiber {n : ℕ} {v : ℤ × ℤ} :
    v ∈ cm2Ib_fiber n ↔ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0 := by
  unfold cm2Ib_fiber
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have h1 : v.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.2, h.1]
    have h2 : v.2 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, h.1]
    have h3 : v.1 ≤ v.1 ^ 2 := Int.le_self_sq v.1
    have h4 : -v.1 ≤ v.1 ^ 2 := by
      have := Int.le_self_sq (-v.1)
      rwa [neg_sq] at this
    have h5 : v.2 ≤ v.2 ^ 2 := Int.le_self_sq v.2
    have h6 : -v.2 ≤ v.2 ^ 2 := by
      have := Int.le_self_sq (-v.2)
      rwa [neg_sq] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The pairs `(a, b)` with `a ≡ 1 (mod 4)`, `b` even and `a ^ 2 + b ^ 2 ≤ 17`. -/
def cm2Ib_small : Finset (ℤ × ℤ) :=
  {(1, 0), (1, 2), (1, -2), (-3, 0), (-3, 2), (-3, -2), (1, 4), (1, -4)}

/-- For `n ≤ 17` the fiber is cut out of the explicit set `cm2Ib_small`. -/
lemma cm2Ib_fiber_small {n : ℕ} (hn : n ≤ 17) :
    cm2Ib_fiber n = cm2Ib_small.filter (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) := by
  have hn' : (n : ℤ) ≤ 17 := by exact_mod_cast hn
  ext ⟨a, b⟩
  simp only [cm2Ib_mem_fiber, cm2Ib_small, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1⟩
    have ha1 : -4 ≤ a := by nlinarith [sq_nonneg b]
    have ha2 : a ≤ 4 := by nlinarith [sq_nonneg b]
    have hb1 : -4 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 4 := by nlinarith [sq_nonneg a]
    have ha : a = 1 ∨ a = -3 := by omega
    have hb : b = -4 ∨ b = -2 ∨ b = 0 ∨ b = 2 ∨ b = 4 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨h, h1⟩
    refine ⟨h1, ?_, ?_⟩ <;> omega

/-- The coefficients `cm2Coeff n` for `n ≤ 17`. -/
lemma cm2Ib_coeff_table {n : ℕ} (hn : n ≤ 17) :
    cm2Coeff n = if n = 1 then 1 else if n = 5 then -4 else if n = 9 then -3 else
      if n = 13 then -4 else if n = 17 then -2 else 0 := by
  rw [cm2Ib_coeff_eq, cm2Ib_fiber_small hn]
  interval_cases n <;> decide

/-- The coefficients `cm2Coeff n` for `n ≤ 17`, one by one. -/
lemma cm2Ib_coeff_values :
    cm2Coeff 0 = 0 ∧ cm2Coeff 1 = 1 ∧ cm2Coeff 2 = 0 ∧ cm2Coeff 3 = 0 ∧ cm2Coeff 4 = 0 ∧
      cm2Coeff 5 = -4 ∧ cm2Coeff 6 = 0 ∧ cm2Coeff 7 = 0 ∧ cm2Coeff 8 = 0 ∧ cm2Coeff 9 = -3 ∧
      cm2Coeff 10 = 0 ∧ cm2Coeff 11 = 0 ∧ cm2Coeff 12 = 0 ∧ cm2Coeff 13 = -4 ∧
      cm2Coeff 14 = 0 ∧ cm2Coeff 15 = 0 ∧ cm2Coeff 16 = 0 ∧ cm2Coeff 17 = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [cm2Ib_coeff_table (by norm_num)]; rfl)

/-! #### Part 2: the integrals of `exp (-a t) * (t - 1)` and `exp (-a t) * log t` over `(1, ∞)` -/

/-- An antiderivative of `exp (-a t) * (t - 1)`. -/
lemma cm2Ib_hasDerivAt {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(Real.exp (-a * t) * (t - 1) / a) - Real.exp (-a * t) / a ^ 2)
      (Real.exp (-a * t) * (t - 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * t) * (-a)) t := by
    have h := ((hasDerivAt_id' t).const_mul (-a)).exp
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 t := (hasDerivAt_id' t).sub_const 1
  have h3 := ((h1.fun_mul h2).div_const a).fun_neg.fun_sub (h1.div_const (a ^ 2))
  have e : -((Real.exp (-a * t) * -a * (t - 1) + Real.exp (-a * t) * 1) / a) -
      Real.exp (-a * t) * -a / a ^ 2 = Real.exp (-a * t) * (t - 1) := by
    field_simp
    ring
  rw [e] at h3
  exact h3

/-- The antiderivative tends to `0` at infinity. -/
lemma cm2Ib_tendsto {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun t : ℝ ↦ -(Real.exp (-a * t) * (t - 1) / a) - Real.exp (-a * t) / a ^ 2)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    simp only [Real.rpow_one] at h
    exact h
  have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
    simp only [Real.rpow_zero, one_mul] at h
    exact h
  have h : Filter.Tendsto
      (fun t : ℝ ↦ -(1 / a) * (t * Real.exp (-a * t)) + (1 / a - 1 / a ^ 2) * Real.exp (-a * t))
      Filter.atTop (nhds (-(1 / a) * 0 + (1 / a - 1 / a ^ 2) * 0)) :=
    (h1.const_mul (-(1 / a))).add (h0.const_mul (1 / a - 1 / a ^ 2))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr fun t ↦ ?_
  field_simp
  ring

/-- `exp (-a t) * (t - 1)` is integrable on `(1, ∞)`. -/
lemma cm2Ib_integrableOn_exp_mul_sub {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * (t - 1)) (Set.Ioi 1) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ cm2Ib_hasDerivAt ha t)
    (fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_of_lt ht)))
    (cm2Ib_tendsto ha)

/-- `∫ t in (1, ∞), exp (-a t) * (t - 1) = exp (-a) / a ^ 2`. -/
lemma cm2Ib_integral_exp_mul_sub {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * (t - 1) = Real.exp (-a) / a ^ 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ cm2Ib_hasDerivAt ha t)
    (fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (le_of_lt ht)))
    (cm2Ib_tendsto ha)]
  rw [mul_one]
  ring

/-- `exp (-a t) * log t` is integrable on `(1, ∞)`: it is dominated by `exp (-a t) * (t - 1)`. -/
lemma cm2Ib_integrableOn_exp_mul_log {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * Real.log t) (Set.Ioi 1) := by
  refine MeasureTheory.Integrable.mono' (cm2Ib_integrableOn_exp_mul_sub ha) ?_ ?_
  · exact (by fun_prop :
      Measurable fun t : ℝ ↦ Real.exp (-a * t) * Real.log t).aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have ht1 : (1 : ℝ) < t := ht
    have h0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

lemma cm2Ib_integral_exp_mul_log_nonneg (a : ℝ) :
    0 ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (le_of_lt ht))

/-- Upper bound: `∫ t in (1, ∞), exp (-a t) * log t ≤ exp (-a) / a ^ 2`, from `log t ≤ t - 1`. -/
lemma cm2Ib_integral_exp_mul_log_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t ≤ Real.exp (-a) / a ^ 2 := by
  rw [← cm2Ib_integral_exp_mul_sub ha]
  refine MeasureTheory.setIntegral_mono_on (cm2Ib_integrableOn_exp_mul_log ha)
    (cm2Ib_integrableOn_exp_mul_sub ha) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : (1 : ℝ) < t := ht
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith)) (Real.exp_pos _).le

/-- A lower bound for an integral over a bounded interval. -/
lemma cm2Ib_le_integral_Ioc {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : MeasureTheory.IntegrableOn f (Set.Ioc a b)) (h : ∀ t ∈ Set.Ioc a b, m ≤ f t) :
    m * (b - a) ≤ ∫ t in Set.Ioc a b, f t := by
  have h1 : ∫ _ in Set.Ioc a b, m = m * (b - a) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm]
  rw [← h1]
  exact MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp)) hf
    measurableSet_Ioc h

/-- The piece of the integral over `(k, k + 1]`, for `1 ≤ k`. -/
lemma cm2Ib_piece {a : ℝ} (ha : 0 < a) {k : ℝ} (hk : 1 ≤ k) :
    Real.exp (-a * (k + 1)) * Real.log k ≤
      ∫ t in Set.Ioc k (k + 1), Real.exp (-a * t) * Real.log t := by
  have hsub : Set.Ioc k (k + 1) ⊆ Set.Ioi 1 := fun t ht ↦ lt_of_le_of_lt hk ht.1
  have h := cm2Ib_le_integral_Ioc (m := Real.exp (-a * (k + 1)) * Real.log k)
    (by linarith : k ≤ k + 1) ((cm2Ib_integrableOn_exp_mul_log ha).mono_set hsub) (fun t ht ↦ by
      have h1 : Real.exp (-a * (k + 1)) ≤ Real.exp (-a * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have h2 : Real.log k ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
      exact mul_le_mul h1 h2 (Real.log_nonneg hk) (Real.exp_pos _).le)
  rw [show k + 1 - k = 1 by ring, mul_one] at h
  exact h

/-- Lower bound: `exp (-3 a) * log 2 + exp (-4 a) * log 3 ≤ ∫ t in (1, ∞), exp (-a t) * log t`,
from the pieces `(2, 3]` and `(3, 4]` of the integral. -/
lemma cm2Ib_integral_exp_mul_log_ge {a : ℝ} (ha : 0 < a) :
    Real.exp (-a * 3) * Real.log 2 + Real.exp (-a * 4) * Real.log 3 ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t := by
  have hint := cm2Ib_integrableOn_exp_mul_log ha
  have h23 : Real.exp (-a * 3) * Real.log 2 ≤
      ∫ t in Set.Ioc (2 : ℝ) 3, Real.exp (-a * t) * Real.log t := by
    have h := cm2Ib_piece ha (k := 2) (by norm_num)
    rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h
  have h34 : Real.exp (-a * 4) * Real.log 3 ≤
      ∫ t in Set.Ioc (3 : ℝ) 4, Real.exp (-a * t) * Real.log t := by
    have h := cm2Ib_piece ha (k := 3) (by norm_num)
    rwa [show (3 : ℝ) + 1 = 4 by norm_num] at h
  have hsub2 : Set.Ioc (2 : ℝ) 3 ⊆ Set.Ioi 1 := fun t ht ↦ lt_trans (by norm_num) ht.1
  have hsub3 : Set.Ioc (3 : ℝ) 4 ⊆ Set.Ioi 1 := fun t ht ↦ lt_trans (by norm_num) ht.1
  have hunion : ∫ t in Set.Ioc (2 : ℝ) 3 ∪ Set.Ioc 3 4, Real.exp (-a * t) * Real.log t =
      (∫ t in Set.Ioc (2 : ℝ) 3, Real.exp (-a * t) * Real.log t) +
        ∫ t in Set.Ioc (3 : ℝ) 4, Real.exp (-a * t) * Real.log t :=
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set hsub2) (hint.mono_set hsub3)
  have hmono : ∫ t in Set.Ioc (2 : ℝ) 3 ∪ Set.Ioc 3 4, Real.exp (-a * t) * Real.log t ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) * Real.log t := by
    refine MeasureTheory.setIntegral_mono_set hint ?_
      (Filter.Eventually.of_forall (Set.union_subset hsub2 hsub3))
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun _ ht ↦
        mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (le_of_lt ht)))
  linarith

/-! #### Part 3: the integrals `J n` and their numerical bounds -/

/-- The integral `J n = ∫ t in (1, ∞), exp (-π n t / 8) * log t`. -/
noncomputable def cm2Ib_J (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t

lemma cm2Ib_J_eq (n : ℕ) :
    cm2Ib_J n =
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(Real.pi / 8 * n) * t) * Real.log t := by
  have h : ∀ t : ℝ, -Real.pi * n * t / 8 = -(Real.pi / 8 * n) * t := fun t ↦ by ring
  simp only [cm2Ib_J, h]

lemma cm2Ib_J_nonneg (n : ℕ) : 0 ≤ cm2Ib_J n := by
  rw [cm2Ib_J_eq]
  exact cm2Ib_integral_exp_mul_log_nonneg _

/-- `J n ≤ x ^ n / (κ ^ 2 * n ^ 2)` with `κ = π / 8` and `x = exp (-κ)`, for `1 ≤ n`. -/
lemma cm2Ib_J_le {n : ℕ} (hn : 1 ≤ n) :
    cm2Ib_J n ≤ Real.exp (-(Real.pi / 8)) ^ n / ((Real.pi / 8) ^ 2 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < Real.pi / 8 * n := by positivity
  have h := cm2Ib_integral_exp_mul_log_le ha
  have e1 : Real.exp (-(Real.pi / 8 * n)) = Real.exp (-(Real.pi / 8)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have e2 : (Real.pi / 8 * n) ^ 2 = (Real.pi / 8) ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [e1, e2] at h
  rw [cm2Ib_J_eq]
  exact h

/-- `0.154 ≤ (π / 8) ^ 2`. -/
lemma cm2Ib_kappa_sq_ge : (0.154 : ℝ) ≤ (Real.pi / 8) ^ 2 := by
  have h := Real.pi_gt_d2
  nlinarith

/-- `exp (-π / 8) ≤ 0.681`. -/
lemma cm2Ib_x_le : Real.exp (-(Real.pi / 8)) ≤ 0.681 := by
  have hpi := Real.pi_gt_d2
  have h1 : 1 + Real.pi / 8 + (Real.pi / 8) ^ 2 / 2 ≤ Real.exp (Real.pi / 8) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have h2 : (1.469 : ℝ) ≤ Real.exp (Real.pi / 8) := by nlinarith
  have h3 : Real.exp (Real.pi / 8) * Real.exp (-(Real.pi / 8)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Real.exp_pos (-(Real.pi / 8))).le]

/-- `0.606 ≤ exp (-π / 8)`. -/
lemma cm2Ib_x_ge : (0.606 : ℝ) ≤ Real.exp (-(Real.pi / 8)) := by
  have h1 := Real.add_one_le_exp (-(Real.pi / 8))
  have h2 := Real.pi_lt_d2
  linarith

lemma cm2Ib_x_pos : 0 < Real.exp (-(Real.pi / 8)) := Real.exp_pos _

lemma cm2Ib_x_lt_one : Real.exp (-(Real.pi / 8)) < 1 := by
  have h := cm2Ib_x_le
  linarith

/-- Numerical form of the upper bound for `J n`. -/
lemma cm2Ib_J_le_num {n : ℕ} (hn : 1 ≤ n) :
    cm2Ib_J n ≤ (0.681 : ℝ) ^ n / (0.154 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx := cm2Ib_x_le
  have hx0 := cm2Ib_x_pos
  have hk := cm2Ib_kappa_sq_ge
  refine (cm2Ib_J_le hn).trans ?_
  gcongr

lemma cm2Ib_one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_one_lt_d9
  linarith

/-- Lower bound for `J 1`. -/
lemma cm2Ib_J_one_ge : (0.288 : ℝ) ≤ cm2Ib_J 1 := by
  have ha : (0 : ℝ) < Real.pi / 8 * ((1 : ℕ) : ℝ) := by positivity
  have h := cm2Ib_integral_exp_mul_log_ge ha
  rw [← cm2Ib_J_eq] at h
  have e3 : Real.exp (-(Real.pi / 8 * ((1 : ℕ) : ℝ)) * 3) = Real.exp (-(Real.pi / 8)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e4 : Real.exp (-(Real.pi / 8 * ((1 : ℕ) : ℝ)) * 4) = Real.exp (-(Real.pi / 8)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e3, e4] at h
  have hx := cm2Ib_x_ge
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hl3 := cm2Ib_one_le_log_three
  have hx3 : (0.2225 : ℝ) ≤ Real.exp (-(Real.pi / 8)) ^ 3 :=
    calc (0.2225 : ℝ) ≤ 0.606 ^ 3 := by norm_num
      _ ≤ Real.exp (-(Real.pi / 8)) ^ 3 := by gcongr
  have hx4 : (0.1348 : ℝ) ≤ Real.exp (-(Real.pi / 8)) ^ 4 :=
    calc (0.1348 : ℝ) ≤ 0.606 ^ 4 := by norm_num
      _ ≤ Real.exp (-(Real.pi / 8)) ^ 4 := by gcongr
  have p3 : (0.2225 : ℝ) * 0.69 ≤ Real.exp (-(Real.pi / 8)) ^ 3 * Real.log 2 :=
    mul_le_mul hx3 hl2 (by norm_num) (by positivity)
  have p4 : (0.1348 : ℝ) * 1 ≤ Real.exp (-(Real.pi / 8)) ^ 4 * Real.log 3 :=
    mul_le_mul hx4 hl3 (by norm_num) (by positivity)
  linarith

/-! #### Part 4: the series -/

lemma cm2Ib_abs_coeff_le (n : ℕ) : |(cm2Coeff n : ℝ)| ≤ 3 * n := by
  have h := abs_cm2Coeff_le n
  have h' : ((|cm2Coeff n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  simpa using h'

/-- The general term is at most `(3 / κ ^ 2) * x ^ n / n` in absolute value, for `1 ≤ n`. -/
lemma cm2Ib_abs_term_le {n : ℕ} (hn : 1 ≤ n) :
    |(cm2Coeff n : ℝ) * cm2Ib_J n| ≤
      3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ n / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 := cm2Ib_x_pos
  rw [abs_mul, abs_of_nonneg (cm2Ib_J_nonneg n)]
  calc |(cm2Coeff n : ℝ)| * cm2Ib_J n
      ≤ (3 * n) * (Real.exp (-(Real.pi / 8)) ^ n / ((Real.pi / 8) ^ 2 * (n : ℝ) ^ 2)) :=
        mul_le_mul (cm2Ib_abs_coeff_le n) (cm2Ib_J_le hn) (cm2Ib_J_nonneg n) (by positivity)
    _ = 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ n / n) := by
        field_simp

/-- The series `∑ cm2Coeff n * J n` converges absolutely. -/
lemma cm2Ib_summable : Summable fun n : ℕ ↦ (cm2Coeff n : ℝ) * cm2Ib_J n := by
  have hx0 := cm2Ib_x_pos
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hx0.le cm2Ib_x_lt_one).mul_left (3 / (Real.pi / 8) ^ 2))
    fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cm2Ib_coeff_values.1, Int.cast_zero, zero_mul, norm_zero]
    positivity
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs]
    refine (cm2Ib_abs_term_le hn).trans ?_
    gcongr
    exact div_le_self (by positivity) hn1

/-- The terms with `n < 18`. -/
lemma cm2Ib_head :
    ∑ i ∈ Finset.range 18, (cm2Coeff i : ℝ) * cm2Ib_J i =
      cm2Ib_J 1 - 4 * cm2Ib_J 5 - 3 * cm2Ib_J 9 - 4 * cm2Ib_J 13 - 2 * cm2Ib_J 17 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ :=
    cm2Ib_coeff_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17]
  push_cast
  ring

/-- The terms with `18 ≤ n`. -/
lemma cm2Ib_tail_ge :
    -(0.0034 : ℝ) ≤ ∑' n : ℕ, (cm2Coeff (n + 18) : ℝ) * cm2Ib_J (n + 18) := by
  have hx0 := cm2Ib_x_pos
  have hx1 := cm2Ib_x_lt_one
  have hx := cm2Ib_x_le
  have hk := cm2Ib_kappa_sq_ge
  have hk0 : (0 : ℝ) < (Real.pi / 8) ^ 2 := by positivity
  have hg := ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left
    (3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ 18 / 18))).neg
  have hle : -(3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ 18 / 18) *
      (1 - Real.exp (-(Real.pi / 8)))⁻¹) ≤
      ∑' n : ℕ, (cm2Coeff (n + 18) : ℝ) * cm2Ib_J (n + 18) := by
    refine hasSum_le (fun n ↦ ?_) hg ((summable_nat_add_iff 18).mpr cm2Ib_summable).hasSum
    have h := cm2Ib_abs_term_le (n := n + 18) (by omega)
    have h18 : (18 : ℝ) ≤ ((n + 18 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 3 / (Real.pi / 8) ^ 2 *
        (Real.exp (-(Real.pi / 8)) ^ (n + 18) / ((n + 18 : ℕ) : ℝ)) ≤
        3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ 18 / 18) *
          Real.exp (-(Real.pi / 8)) ^ n := by
      calc 3 / (Real.pi / 8) ^ 2 *
            (Real.exp (-(Real.pi / 8)) ^ (n + 18) / ((n + 18 : ℕ) : ℝ))
          ≤ 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ (n + 18) / 18) := by
            gcongr
        _ = 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ 18 / 18) *
              Real.exp (-(Real.pi / 8)) ^ n := by
            rw [pow_add]
            ring
    have h3 := neg_abs_le ((cm2Coeff (n + 18) : ℝ) * cm2Ib_J (n + 18))
    linarith
  have hA : 3 / (Real.pi / 8) ^ 2 ≤ (19.49 : ℝ) := by
    rw [div_le_iff₀ hk0]
    linarith
  have hB : Real.exp (-(Real.pi / 8)) ^ 18 / 18 ≤ (0.0000552 : ℝ) :=
    calc Real.exp (-(Real.pi / 8)) ^ 18 / 18 ≤ (0.681 : ℝ) ^ 18 / 18 := by gcongr
      _ ≤ 0.0000552 := by norm_num
  have hD : (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤ (3.14 : ℝ) :=
    calc (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤ (0.319 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
      _ ≤ 3.14 := by norm_num
  have hD0 : 0 ≤ (1 - Real.exp (-(Real.pi / 8)))⁻¹ := inv_nonneg.mpr (by linarith)
  have hprod : 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ 18 / 18) *
      (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤ 19.49 * 0.0000552 * 3.14 := by
    gcongr
  have hnum : (19.49 : ℝ) * 0.0000552 * 3.14 ≤ 0.0034 := by norm_num
  linarith

/-- **I2b.** The derivative at `1` of the completed L-function of `y² = x³ - 2x` is positive. -/
theorem tsum_cm2Coeff_J_pos :
    0 < ∑' n : ℕ, (cm2Coeff n : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * n * t / 8) * Real.log t := by
  show 0 < ∑' n : ℕ, (cm2Coeff n : ℝ) * cm2Ib_J n
  rw [← cm2Ib_summable.sum_add_tsum_nat_add 18, cm2Ib_head]
  have htail := cm2Ib_tail_ge
  have h1 := cm2Ib_J_one_ge
  have h5 : cm2Ib_J 5 ≤ 0.0381 := (cm2Ib_J_le_num (by norm_num)).trans (by norm_num)
  have h9 : cm2Ib_J 9 ≤ 0.00253 := (cm2Ib_J_le_num (by norm_num)).trans (by norm_num)
  have h13 : cm2Ib_J 13 ≤ 0.000261 := (cm2Ib_J_le_num (by norm_num)).trans (by norm_num)
  have h17 : cm2Ib_J 17 ≤ 0.000033 := (cm2Ib_J_le_num (by norm_num)).trans (by norm_num)
  linarith

end OMACM2

end cm2Ib_piece

section cm2J_piece

namespace OMACM2



/-! Absolute convergence of the Dirichlet series of `cm2Coeff` on the half plane `3 / 2 < s.re`.

  Write `σ = s.re`. The norm of the `n`-th term is `|cm2Coeff n| / n ^ σ`, which is at most the
  sum of `|cm2Weight a b| / n ^ σ` over the pairs `(a, b)` with `a ^ 2 + b ^ 2 = n`. The weight
  `cm2Weight a b` is one of `a`, `-a`, `-b`, `b`, so its absolute value is at most the sup norm
  `max |a| |b|` of the pair. Hence each summand is at most `(max |a| |b|) ^ (-(2 * σ - 1))`, and
  the lattice sum of `(max |a| |b|) ^ (-k)` over all pairs of integers converges for `2 < k`. The
  fibers of `(a, b) ↦ a ^ 2 + b ^ 2` are pairwise disjoint, so the sums over the fibers form a
  summable family indexed by `n`. -/

/-- The lattice sum of the sup norm to the power `-k` over the pairs of integers converges
  for `2 < k`. -/
lemma cm2J_summable_lattice {k : ℝ} (hk : 2 < k) :
    Summable (fun v : ℤ × ℤ ↦ ‖![v.1, v.2]‖ ^ (-k)) :=
  ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr (EisensteinSeries.summable_one_div_norm_rpow hk)

/-- The square of the sup norm of a pair of integers is at most the sum of the two squares. -/
lemma cm2J_norm_sq_le (a b : ℤ) : ‖![a, b]‖ ^ 2 ≤ ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  have ha : ((a.natAbs : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hb : ((b.natAbs : ℕ) : ℝ) ^ 2 = (b : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow]
  rcases max_choice a.natAbs b.natAbs with h | h
  · rw [h, ha]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h, hb]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The weight of a pair is, up to sign, one of its two entries. -/
lemma cm2J_weight_cases (a b : ℤ) :
    cm2Weight a b = a ∨ cm2Weight a b = -a ∨ cm2Weight a b = -b ∨ cm2Weight a b = b := by
  unfold cm2Weight
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The absolute value of the weight of a pair is at most the sup norm of the pair. -/
lemma cm2J_abs_weight_le (a b : ℤ) : ((|cm2Weight a b| : ℤ) : ℝ) ≤ ‖![a, b]‖ := by
  rcases cm2J_weight_cases a b with h | h | h | h
  · rw [h]
    exact EisensteinSeries.abs_le_left_of_norm b a
  · rw [h, abs_neg]
    exact EisensteinSeries.abs_le_left_of_norm b a
  · rw [h, abs_neg]
    exact EisensteinSeries.abs_le_right_of_norm b a
  · rw [h]
    exact EisensteinSeries.abs_le_right_of_norm b a

/-- The pointwise bound: if `a ^ 2 + b ^ 2 = n` then `|cm2Weight a b| / n ^ σ` is at most the
  sup norm of `(a, b)` to the power `-(2 * σ - 1)`. -/
lemma cm2J_abs_div_le {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    ((|cm2Weight a b| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤ ‖![a, b]‖ ^ (-(2 * σ - 1)) := by
  have hM0 : 0 ≤ ‖![a, b]‖ := norm_nonneg _
  have haM : ((|cm2Weight a b| : ℤ) : ℝ) ≤ ‖![a, b]‖ := cm2J_abs_weight_le a b
  have hM2 : ‖![a, b]‖ ^ 2 ≤ (n : ℝ) := by
    have h2 := cm2J_norm_sq_le a b
    rw [h] at h2
    exact_mod_cast h2
  rcases hM0.eq_or_lt with hM | hM
  · -- the sup norm vanishes, so the left-hand side is nonpositive
    have ha0 : ((|cm2Weight a b| : ℤ) : ℝ) ≤ 0 := by rw [hM]; exact haM
    exact (div_nonpos_of_nonpos_of_nonneg ha0 (Real.rpow_nonneg (Nat.cast_nonneg n) σ)).trans
      (Real.rpow_nonneg hM0 _)
  · -- the sup norm `M` is positive: `|w| / n ^ σ ≤ M / (M ^ 2) ^ σ = M ^ (1 - 2 * σ)`
    have hpow : ‖![a, b]‖ ^ (2 * σ) ≤ (n : ℝ) ^ σ := by
      rw [Real.rpow_mul hM0, Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) hM2 hσ
    have hpos : 0 < ‖![a, b]‖ ^ (2 * σ) := Real.rpow_pos_of_pos hM _
    have hEq : ‖![a, b]‖ ^ (-(2 * σ - 1)) = ‖![a, b]‖ / ‖![a, b]‖ ^ (2 * σ) := by
      rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hM, Real.rpow_one]
    rw [hEq]
    exact div_le_div₀ hM0 haM hpos hpow

/-- The bound for a finite sum over pairs in the fiber of `(a, b) ↦ a ^ 2 + b ^ 2` over `n`. -/
lemma cm2J_abs_sum_div_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    ((|∑ v ∈ S, cm2Weight v.1 v.2| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤
      ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) := by
  have h1 : ((|∑ v ∈ S, cm2Weight v.1 v.2| : ℤ) : ℝ) ≤
      ∑ v ∈ S, ((|cm2Weight v.1 v.2| : ℤ) : ℝ) := by
    rw [← Int.cast_sum, Int.cast_le]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ((|∑ v ∈ S, cm2Weight v.1 v.2| : ℤ) : ℝ) / (n : ℝ) ^ σ
      ≤ (∑ v ∈ S, ((|cm2Weight v.1 v.2| : ℤ) : ℝ)) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = ∑ v ∈ S, ((|cm2Weight v.1 v.2| : ℤ) : ℝ) / (n : ℝ) ^ σ := Finset.sum_div _ _ _
    _ ≤ ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) :=
        Finset.sum_le_sum (fun v hv ↦ cm2J_abs_div_le hσ (hS v hv))

/-- Sums over finite subsets of the fibers of `(a, b) ↦ a ^ 2 + b ^ 2` of the sup norm to the
  power `-k` form a summable family for `2 < k`. -/
lemma cm2J_summable_fiber_sums {k : ℝ} (hk : 2 < k) (S : ℕ → Finset (ℤ × ℤ))
    (hS : ∀ n, ∀ v ∈ S n, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    Summable (fun n : ℕ ↦ ∑ v ∈ S n, ‖![v.1, v.2]‖ ^ (-k)) := by
  have hG := cm2J_summable_lattice hk
  have hG0 : ∀ v : ℤ × ℤ, 0 ≤ ‖![v.1, v.2]‖ ^ (-k) :=
    fun v ↦ Real.rpow_nonneg (norm_nonneg _) _
  -- the sets `S n` are pairwise disjoint, as `n` is determined by any element of `S n`
  have hdisj : ∀ N : ℕ, Set.PairwiseDisjoint (↑(Finset.range N)) S := by
    intro N i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hij (Nat.cast_injective (R := ℤ) ((hS i v hvi).symm.trans (hS j v hvj)))
  -- hence every finite sum of the family is bounded by the full lattice sum
  refine summable_of_sum_range_le (c := ∑' v : ℤ × ℤ, ‖![v.1, v.2]‖ ^ (-k))
    (fun n ↦ Finset.sum_nonneg (fun v _ ↦ hG0 v)) (fun N ↦ ?_)
  rw [← Finset.sum_biUnion (hdisj N)]
  exact hG.sum_le_tsum _ (fun v _ ↦ hG0 v)

/-- The pairs in the index set of the sum defining `cm2Coeff n` satisfy `a ^ 2 + b ^ 2 = n`. -/
lemma cm2J_mem_filter (n : ℕ) :
    ∀ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
      (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0),
      v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) :=
  fun _ hv ↦ (Finset.mem_filter.mp hv).2.1

theorem lseriesSummable_cm2Coeff {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cm2Coeff n : ℤ) : ℂ)) s := by
  have hσ : 0 ≤ s.re := by linarith
  have hk : (2 : ℝ) < 2 * s.re - 1 := by linarith
  refine Summable.of_norm_bounded (cm2J_summable_fiber_sums hk _ cm2J_mem_filter) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact Finset.sum_nonneg (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  · rw [Complex.norm_intCast, ← Int.cast_abs]
    exact cm2J_abs_sum_div_le hσ _ (cm2J_mem_filter n)

end OMACM2

end cm2J_piece

namespace OMACM2

/-! ### Glue and final assembly (coordinator) -/

theorem cm2Coeff_zero : cm2Coeff 0 = 0 := by
  unfold cm2Coeff
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨-, h, h4, -⟩ := Finset.mem_filter.mp hv
  have h0 : v.1 = 0 := by
    have h' : v.1 ^ 2 + v.2 ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  rw [h0] at h4
  norm_num at h4

theorem W2_map_eq : W2.map (Int.castRingHom ℚ) = E2 := by
  ext <;> simp [W2]

theorem W2_Δ : W2.Δ = 512 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem not_dvd_W2_Δ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ W2.Δ := by
  rw [W2_Δ]
  intro h
  have h' : p ∣ 2 ^ 9 := by
    have : (p : ℤ) ∣ ((2 ^ 9 : ℕ) : ℤ) := by simpa using h
    exact Int.natCast_dvd_natCast.mp this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))

/-- The coefficient of the L-function of `E2` at an odd prime. -/
theorem LFunction_E2_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    E2.LFunction p = cm2Coeff p := by
  haveI := isElliptic_E2
  haveI : Fact p.Prime := ⟨hp⟩
  have hb := (OMAAE.bridge E2 W2 1 (by rw [one_smul, W2_map_eq]) p hp (not_dvd_W2_Δ hp hp2)).1
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 := hp.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exact absurd ((h2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm hp2
      · exact h
    omega
  rcases hmod with h1 | h3
  · obtain ⟨A, B, hAB, hN⟩ := (OMACM.card_point_mod p hp2).2 h1
    have h8 := OMACM.card_point_mod_eight p h1
    rw [hN] at h8
    have hA4 : A % 4 = 1 := by omega
    have hp1 : (p : ℤ) % 4 = 1 := by omega
    have hB2 : B % 2 = 0 := by
      have hA2 : A % 2 = 1 := by omega
      have hsq : (A ^ 2 + B ^ 2) % 2 = 1 := by rw [hAB]; omega
      rcases Int.emod_two_eq_zero_or_one B with hB | hB
      · exact hB
      · exfalso
        have e1 : A ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hA2]; norm_num
        have e2 : B ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hB]; norm_num
        omega
    rw [hb, card_point_mod2_eq p h1 A B hA4 hB2 hAB hN, cm2Coeff_prime_one hp h1 A B hA4 hB2 hAB]
    ring
  · have hN := (card_point_mod2 p hp2).1 h3
    rw [hb, hN, cm2Coeff_prime_three hp h3]
    push_cast
    ring

/-- The coefficients of the L-function of `E2` are the theta coefficients. -/
theorem LFunction_E2_eq (n : ℕ) : E2.LFunction n = cm2Coeff n := by
  haveI := isElliptic_E2
  have hmult := OMAHecke.isMultiplicative_LFunction (E2 : WeierstrassCurve ℚ)
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨cm2Coeff, cm2Coeff_zero⟩ : ArithmeticFunction ℤ) :=
    ⟨cm2Coeff_one, fun {m n} h ↦ cm2Coeff_mul h⟩
  have key : (E2.LFunction : ArithmeticFunction ℤ) = ⟨cm2Coeff, cm2Coeff_zero⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hp
    show E2.LFunction (p ^ i) = cm2Coeff (p ^ i)
    by_cases hp2 : p = 2
    · subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, cm2Coeff_one]
      · rw [LFunction_E2_two_pow, cm2Coeff_two_pow]
    · have hrec := (OMAAE.bridge E2 W2 1 (by rw [one_smul, W2_map_eq]) p hp (not_dvd_W2_Δ hp hp2)).2
      induction i using Nat.twoStepInduction with
      | zero => rw [pow_zero, hmult.map_one, cm2Coeff_one]
      | one => rw [pow_one, LFunction_E2_prime hp hp2]
      | more j ih0 ih1 =>
        rw [hrec j, cm2Coeff_prime_pow hp hp2 j, ih0, ih1, LFunction_E2_prime hp hp2]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f n) key

theorem cm2_bound (n : ℕ) : |((cm2Coeff n : ℤ) : ℝ)| ≤ 3 * n := by
  have h := abs_cm2Coeff_le n
  have h' : ((|cm2Coeff n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  simpa using h'

/-- The derivative of the completed L-function at 1 is positive. -/
theorem theta2_log_integral_pos :
    0 < ∫ t in Set.Ioi (1 : ℝ),
      (∑' n : ℕ, (cm2Coeff n : ℝ) * Real.exp (-Real.pi * n * t / 8)) * Real.log t := by
  rw [integral_theta_log_eq_tsum (fun n : ℕ ↦ (cm2Coeff n : ℝ)) cm2_bound]
  exact tsum_cm2Coeff_J_pos

/-- **The weak Birch and Swinnerton-Dyer conjecture holds for the curve `y² = x³ - 2x`**,
whose rank is 1. -/
theorem weakBSD_E2 : WeierstrassCurve.Affine.NumberField.WeakBSD E2 := by
  obtain ⟨L, hLdiff, hLeq, hord⟩ := exists_entire_of_theta_fe_odd (fun n : ℕ ↦ (cm2Coeff n : ℝ))
    (by rw [cm2Coeff_zero, Int.cast_zero]) cm2_bound
    (fun t ht ↦ theta2_functional_equation ht) theta2_log_integral_pos
    (fun s hs ↦ by
      have h := lseriesSummable_cm2Coeff hs
      have e : (fun n : ℕ ↦ (((cm2Coeff n : ℝ)) : ℂ)) = fun n : ℕ ↦ ((cm2Coeff n : ℤ) : ℂ) := by
        funext n
        simp
      rw [e]
      exact h)
  refine ⟨L, ⟨fun z ↦ (hLdiff.analyticAt z).meromorphicAt, fun s hs ↦ ?_⟩, ?_⟩
  · rw [hLeq s hs]
    show LSeries (fun n : ℕ ↦ (((cm2Coeff n : ℝ)) : ℂ)) s = LSeries ((↑) ∘ E2.LFunction) s
    congr 1
    funext n
    simp [LFunction_E2_eq]
  · rw [finrank_point_E2, hord]
    rfl

end OMACM2

/-- The theorem is the instance of the catalogue statement `WeierstrassCurve.Affine.Rat.weakBSD`
at the curve `E2`. -/
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM2.E2 OMACM2.isElliptic_E2) :=
  OMACM2.weakBSD_E2
