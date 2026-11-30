import OMAMW

/-
# The Hasse-Weil conjecture for every elliptic curve over ℚ with j-invariant 1728
# (the curves y^2 = x^3 + a x: complex multiplication by ℤ[i]), with the quartic reciprocity law it needs

Produced during the live event of 29-30 November 2026 on the Birch and Swinnerton-Dyer conjecture
(FormalConjectures/Millennium/BSD.lean; HasMeromorphicContinuation and HasAnalyticContinuation are the definitions
of FormalConjectures/Wikipedia/HasseWeil.lean).

Main theorems (last part of the file, namespace OMAQR):

  theorem leadH_hasseWeil_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j = 1728) :
      ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
        HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = k

  theorem leadH_exists_hasAnalyticContinuation_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic]
      (hj : E.j = 1728) : ∃ L, HasseWeil.HasAnalyticContinuation E L

  theorem hasseWeil_j1728 (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a) :
      ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
        HasseWeil.HasMeromorphicContinuation (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) L ∧
        meromorphicOrderAt L 1 = k
  (and leadH_hasseWeil_j1728_rat for every nonzero rational a).

  theorem leadH_quartic_reciprocity: the quartic reciprocity law between an odd rational prime q and a Gaussian
      prime A + B i of norm p (A ≡ 1 mod 4, B even), stated as congruences in the Gaussian integers.

So the L-series of every elliptic curve over ℚ with j = 1728 extends to an entire function, whose order at s = 1 is
a natural number: this is hypothesis H1 of the reduction WeierstrassCurve.Affine.Rat.weakBSD.R3 for all these
curves. It says nothing about ranks. Axioms of all the theorems above: propext, Classical.choice, Quot.sound.

Import: the single import OMAMW is the library copy of the merged proof
proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.lean (git blob 86006b98cb8ae9d4ade51748b3dcf14fca6f9132) of the
repository lefttosolve2/open-math-agents described in the header of weakBSD_j1728.lean (same directory), built in
the same way. It is used by the first parts only.

Structure.
  Parts 1 to 4: the content of hasseWeil_twists.lean (weak BSD for the eight curves y^2 = x^3 - D x,
         D = ±1, ±2, ±4, ±8, and Hasse-Weil for their quadratic twists), used as a library: the bridge from the
         L-function of Mathlib to point counts, the trace of Frobenius of y^2 = x^3 - d x modulo p, additive
         reduction at the bad primes, and the general analytic statement that a Dirichlet series whose
         coefficients are sums over the circles u^2 + v^2 = m of φa(u, v) u + φb(u, v) v with periodic weights
         has an entire continuation.
  Part 5 (namespace OMAQR, modules LeadHA ... LeadHN):
     leadH_hasseWeil_of_good   given a quartic Hecke character ε of a (periodic, multiplicative on the Gaussian
              integers u + v i with u ≡ 1 mod 4, v even, and computing the trace of Frobenius of
              y^2 = x^3 + a x at the primes p = A^2 + B^2 as 2 Re(ε(A + B i)(A + B i))), the coefficients of the
              L-function are lattice sums with periodic weights, hence the continuation.
     leadH_good_mul, leadH_good_neg_one, leadH_good_two, leadH_good_of_primes   such characters multiply in a,
              and exist for a = -1 and a = 2 (quartic character of 2); this reduces everything to odd primes.
     leadH_epsQ_eq, leadH_good_prime, leadH_quartic_reciprocity   quartic reciprocity for an odd rational prime q
              and a Gaussian prime, by the Gauss and Jacobi sums of Mathlib and the Frobenius relation in the
              algebraic closure of ZMod q.
     leadH_eps, leadH_LFunction_eq_latticeCoeff_explicit   the explicit character of period 8 |a| and the
              coefficients of the L-function as an explicit lattice sum.
     hasseWeil_j1728, leadH_hasseWeil_j1728_rat, leadH_hasseWeil_of_j_eq_1728,
     leadH_exists_hasAnalyticContinuation_of_j_eq_1728, leadH_lseriesSummable_of_j_eq_1728.
-/

/- Library: everything proved so far (weak BSD for the eight curves; Hasse-Weil for their twists). -/

/- Library: weak BSD for the eight curves y^2 = x^3 - D x (namespaces OMAHecke, OMABridge, OMAAE, OMACM, OMACME,
   OMACM2, OMACM8, OMAJ1728). -/

/- Library: the two finished projects (y^2 = x^3 - 4x, namespace OMACM; y^2 = x^3 - 2x, namespace OMACM2)
   with their common tools (OMAHecke, OMABridge, OMAAE). -/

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

section cmA_piece

/-! The rational points of the elliptic curve y^2 = x^3 - 4x form a finite group.

The two results of this file are

* `OMACM.isElliptic_E4`: the curve is elliptic, its discriminant being 4096;
* `OMACM.finrank_point_E4`: its group of rational points has rank zero.

A rational point (x, y) with y nonzero would give the rational point u = y / (2 x),
v = x / 4 + 1 / x with u nonzero on the quartic v^2 = u^4 + 1. Clearing denominators gives integers
a, b, c with a and b nonzero and a^4 + b^4 = c^2, which Fermat showed to be impossible
(`not_fermat_42`). Hence the rational points are the point at infinity and the three points
(0, 0), (2, 0), (-2, 0), and a finite abelian group has rank zero.
-/

namespace OMACM


/-- The discriminant of E4 is 4096, the twelfth power of 2. -/
lemma cmA_discr_E4 : E4.Δ = 4096 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve E4 is elliptic: its discriminant 4096 is a unit of the rationals. -/
theorem isElliptic_E4 : E4.IsElliptic :=
  ⟨by rw [cmA_discr_E4]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- A rational number whose square is an integer is an integer. -/
lemma cmA_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- The quartic v^2 = u^4 + 1 has no rational point with u nonzero (Fermat, exponent four). -/
lemma cmA_quartic {u v : ℚ} (hu : u ≠ 0) : v ^ 2 ≠ u ^ 4 + 1 := by
  intro h
  have key : (v * (u.den : ℚ) ^ 2) ^ 2 = ((u.num ^ 4 + (u.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num u, mul_pow, h]
    ring
  obtain ⟨c, hc⟩ := cmA_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  exact not_fermat_42 (Rat.num_ne_zero.mpr hu) (Int.natCast_ne_zero.mpr u.den_ne_zero)
    (by exact_mod_cast key.symm)

/-- A rational solution of y^2 = x^3 - 4x has y = 0. -/
lemma cmA_y_eq_zero {x y : ℚ} (h : y ^ 2 = x ^ 3 - 4 * x) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (by simpa using h)
  refine cmA_quartic (u := y / (2 * x)) (v := x / 4 + 1 / x)
    (div_ne_zero hy (mul_ne_zero two_ne_zero hx)) ?_
  have hy4 : y ^ 4 = (x ^ 3 - 4 * x) ^ 2 := by rw [← h]; ring
  rw [div_pow, hy4]
  field_simp
  ring

/-- The Weierstrass equation of E4 in explicit form. -/
lemma cmA_equation_iff (x y : ℚ) : E4.Equation x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -4 * x + 0 ↔ y ^ 2 = x ^ 3 - 4 * x
  constructor <;> intro h <;> linear_combination h

/-- The affine rational points of E4 have y = 0 and x equal to 0, 2 or -2. -/
lemma cmA_affine_points {x y : ℚ} (h : E4.Equation x y) :
    (x = 0 ∨ x = 2 ∨ x = -2) ∧ y = 0 := by
  have he := (cmA_equation_iff x y).mp h
  have hy : y = 0 := cmA_y_eq_zero he
  subst hy
  have h3 : x * ((x - 2) * (x + 2)) = 0 := by linear_combination -he
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact Or.inl h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))

/-- The group of rational points of E4 is finite. -/
theorem cmA_finite_point_E4 : Finite E4.Point := by
  have hsub : {xy : ℚ × ℚ | E4.Nonsingular xy.1 xy.2} ⊆ {(0, 0), (2, 0), (-2, 0)} := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, rfl⟩ := cmA_affine_points h.1
    rcases hx with rfl | rfl | rfl <;> simp
  have hfin : {xy : ℚ × ℚ | E4.Nonsingular xy.1 xy.2}.Finite := (Set.toFinite _).subset hsub
  have : Finite {xy : ℚ × ℚ // E4.Nonsingular xy.1 xy.2} := hfin.to_subtype
  exact Finite.of_equiv (Option {xy : ℚ × ℚ // E4.Nonsingular xy.1 xy.2})
    E4.nonsingularPointEquiv.symm

/-- A finite abelian group has rank zero over the integers. -/
lemma cmA_finrank_int_of_finite (M : Type*) [AddCommGroup M] [Finite M] :
    Module.finrank ℤ M = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero <| rank_eq_zero_iff.mpr fun x =>
    ⟨(Nat.card M : ℤ), Int.natCast_ne_zero.mpr Nat.card_pos.ne', by
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'⟩

/-- The group of rational points of E4 has rank zero. -/
theorem finrank_point_E4 : Module.finrank ℤ E4.Point = 0 := by
  have := cmA_finite_point_E4
  exact cmA_finrank_int_of_finite E4.Point

end OMACM

end cmA_piece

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

section cmD_piece

namespace OMACM


/-- The pairs (a, b) with a = 1 mod 4 and b even are closed under Gaussian multiplication. -/
lemma cmD_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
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

/-- Cancellation: if (a, b) and the product (a, b) (c, d) are such pairs, then so is (c, d). -/
lemma cmD_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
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
lemma cmD_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

/-- If a ^ 2 + b ^ 2 is odd then exactly one of a, b is odd. -/
lemma cmD_mod_parity {a b : ℤ} (h : (a * a - -1 * b * b) % 2 = 1) :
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

/-- The set of the Gaussian integers of norm n with real part 1 mod 4 and even imaginary part. -/
noncomputable def cmDSet (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

/-- Membership in the set: the box in the definition is large enough. -/
lemma cmD_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cmDSet n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cmDSet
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

/-- The coefficient is the sum of the real parts of the elements of the set. -/
lemma cmD_coeff_eq_sum (n : ℕ) : cmCoeff n = ∑ α ∈ cmDSet n, α.re := by
  unfold cmCoeff cmDSet
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- The sum of the elements of the set, as a Gaussian integer. -/
noncomputable def cmDSum (n : ℕ) : GaussianInt := ∑ α ∈ cmDSet n, α

/-- The real part of a finite sum of Gaussian integers. -/
lemma cmD_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- The imaginary part of a finite sum of Gaussian integers. -/
lemma cmD_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

/-- The coefficient is the real part of the sum of the elements of the set. -/
lemma cmD_sum_re (n : ℕ) : (cmDSum n).re = cmCoeff n := by
  rw [cmD_coeff_eq_sum, cmDSum, cmD_re_sum]

/-- The set is stable under complex conjugation. -/
lemma cmD_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cmDSet n) : star α ∈ cmDSet n := by
  rw [cmD_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

/-- The sum of the elements of the set is a rational integer. -/
lemma cmD_sum_im (n : ℕ) : (cmDSum n).im = 0 := by
  rw [cmDSum, cmD_im_sum]
  have h : ∑ α ∈ cmDSet n, (star α).im = ∑ α ∈ cmDSet n, α.im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact cmD_star_mem ha
    · intro a ha
      exact cmD_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  omega

/-- The set is empty unless n is 1 mod 4. -/
lemma cmD_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cmDSet n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cmD_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cmD_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

/-- The coefficient vanishes unless n is 1 mod 4. -/
lemma cmD_coeff_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cmCoeff n = 0 := by
  rw [cmD_coeff_eq_sum, cmD_set_eq_empty h, Finset.sum_empty]

/-- The coefficient at 0 vanishes. -/
lemma cmD_coeff_zero : cmCoeff 0 = 0 :=
  cmD_coeff_eq_zero (by norm_num)

/-- A Gaussian integer is a unit exactly when its norm is one. -/
lemma cmD_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

/-- The units of the Gaussian integers are 1, -1, i, -i. -/
lemma cmD_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cmD_norm_eq_one_iff u).mpr hu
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
lemma cmD_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cmD_unit_cases u.isUnit with hu | hu | hu | hu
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
lemma cmD_exists_unit {α : GaussianInt} (h : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ (u * α).re % 4 = 1 ∧ (u * α).im % 2 = 0 := by
  rw [Zsqrtd.norm_def] at h
  have hI : IsUnit (⟨0, 1⟩ : GaussianInt) := (cmD_norm_eq_one_iff _).mp rfl
  have hI' : IsUnit (⟨0, -1⟩ : GaussianInt) := (cmD_norm_eq_one_iff _).mp rfl
  rcases cmD_mod_parity h with ⟨ha, hb⟩ | ⟨ha, hb⟩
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
lemma cmD_set_one : cmDSet 1 = {1} := by
  ext α
  rw [cmD_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cmD_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cmD_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

/-- The sum over the elements of norm 1 is 1. -/
lemma cmD_sum_one : cmDSum 1 = 1 := by
  rw [cmDSum, cmD_set_one, Finset.sum_singleton]

/-- The sets are closed under multiplication. -/
lemma cmD_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet m) (hγ : γ ∈ cmDSet n) :
    β * γ ∈ cmDSet (m * n) := by
  rw [cmD_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cmD_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

/-- Cancellation: if β of norm k and β γ of norm k m are in the sets, so is γ, of norm m. -/
lemma cmD_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet k)
    (h : β * γ ∈ cmDSet (k * m)) : γ ∈ cmDSet m := by
  rw [cmD_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cmD_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cmD_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

/-- The sets are closed under powers. -/
lemma cmD_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cmDSet n) (k : ℕ) :
    β ^ k ∈ cmDSet (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cmD_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cmD_mul_mem ih hβ

/-- The norm of gcd(α, m) is m when the norm of α is m n with m and n coprime. -/
lemma cmD_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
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
lemma cmD_exists_factor {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α ∈ cmDSet (m * n)) : ∃ β ∈ cmDSet m, ∃ γ ∈ cmDSet n, β * γ = α := by
  have hα' := cmD_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm4 : α.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    exact cmD_mod_norm h2 h3
  have hg := cmD_norm_gcd h h1'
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
  obtain ⟨u, hu, hu1, hu2⟩ := cmD_exists_unit (α := g) (by rw [hg]; exact hm2)
  have hβ : u * g ∈ cmDSet m := by
    rw [cmD_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [Zsqrtd.norm_mul, hg, (cmD_norm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, cmD_mem_of_mul_mem hβ hα, hγ.symm⟩

/-- Gaussian integers with coprime norms are coprime. -/
lemma cmD_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : GaussianInt} (hβ : β.norm = m)
    (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : GaussianInt) * star β, (v : GaussianInt) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hβ]
  have h2 : γ * star γ = ((n : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : GaussianInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : GaussianInt) * h1 + (v : GaussianInt) * h2 + h3

/-- Uniqueness of the factorization. -/
lemma cmD_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : GaussianInt}
    (hβ : β ∈ cmDSet m) (hβ' : β' ∈ cmDSet m) (hγ : γ ∈ cmDSet n) (hγ' : γ' ∈ cmDSet n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [cmD_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (cmD_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (cmD_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    cmD_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [Zsqrtd.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

/-- The sums are multiplicative for coprime arguments. -/
lemma cmD_sum_mul {m n : ℕ} (h : m.Coprime n) : cmDSum (m * n) = cmDSum m * cmDSum n := by
  have himg : cmDSet (m * n) = (cmDSet m ×ˢ cmDSet n).image
      (fun q : GaussianInt × GaussianInt => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := cmD_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact cmD_mul_mem hβ hγ
  unfold cmDSum
  rw [himg, Finset.sum_image, Finset.sum_product, Finset.sum_mul_sum]
  rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
  rw [Finset.mem_coe, Finset.mem_product] at hq hq'
  obtain ⟨e1, e2⟩ := cmD_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
  exact Prod.ext e1 e2

/-- For a prime p = 3 mod 4 the elements of norm p ^ (j + 2) are -p times those of norm p ^ j. -/
lemma cmD_sum_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    cmDSum (p ^ (j + 2)) = -(p : GaussianInt) * cmDSum (p ^ j) := by
  have hfact : Fact p.Prime := Fact.mk hp
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hpp : -(p : GaussianInt) ∈ cmDSet (p * p) := by
    rw [cmD_mem_set]
    refine ⟨?_, ?_, ?_⟩
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, Nat.cast_mul]
    · rw [Zsqrtd.re_neg, Zsqrtd.re_natCast]
      omega
    · rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
      omega
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : cmDSet (p ^ (j + 2)) =
      (cmDSet (p ^ j)).image (fun β => -(p : GaussianInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := cmD_mem_set.mp hα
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
      exact cmD_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact cmD_mul_mem hpp hβ
  unfold cmDSum
  rw [himg, Finset.sum_image, Finset.mul_sum]
  intro x _ y _ hxy
  exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy

/-- A Gaussian integer whose norm is a prime number is prime. -/
lemma cmD_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cmD_norm_eq_one_iff w).mpr hu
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
lemma cmD_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cmD_star_mem hw
  rw [cmD_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cmD_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cmD_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

/-- The elements of norm p ^ (k + 1) are w ^ (k + 1) and star w times the elements of norm p ^ k. -/
lemma cmD_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSet (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cmDSet (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cmDSet (p ^ (k + 1)) := cmD_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cmD_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cmD_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cmD_mem_set.mp hα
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
      have hwpow' := cmD_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cmD_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cmD_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cmD_mul_mem hs hβ

/-- The corresponding formula for the sums. -/
lemma cmD_sum_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSum (p ^ (k + 1)) = w ^ (k + 1) + star w * cmDSum (p ^ k) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cmDSet (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cmD_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cmDSet (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold cmDSum
  rw [cmD_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum]

/-- The sum for a prime p is the trace of any element of the sets of norm p. -/
lemma cmD_sum_prime {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    cmDSum p = w + star w := by
  have hs := cmD_sum_succ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, cmD_sum_one, mul_one] at hs
  exact hs

/-- The recurrence for the sums at the powers of a prime p which is a norm from the sets. -/
lemma cmD_sum_rec {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSum (p ^ (k + 2)) =
      (w + star w) * cmDSum (p ^ (k + 1)) - (p : GaussianInt) * cmDSum (p ^ k) := by
  have h1 : cmDSum (p ^ (k + 2)) = w ^ (k + 2) + star w * cmDSum (p ^ (k + 1)) :=
    cmD_sum_succ hp hw (k + 1)
  have h2 := cmD_sum_succ hp hw k
  have h3 : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cmD_mem_set.mp hw).1]
    exact Int.cast_natCast p
  linear_combination h1 + (-w) * h2 - cmDSum (p ^ k) * h3

/-- A prime p = 1 mod 4 is the norm of an element of the sets. -/
lemma cmD_exists_mem_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : ∃ w, w ∈ cmDSet p := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnorm : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp only
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = p := by rw [hab]
    push_cast at e
    linarith
  obtain ⟨u, hu, hu1, hu2⟩ :=
    cmD_exists_unit (α := ⟨(a : ℤ), (b : ℤ)⟩) (by rw [hnorm]; omega)
  refine ⟨u * ⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [cmD_mem_set]
  refine ⟨?_, hu1, hu2⟩
  rw [Zsqrtd.norm_mul, hnorm, (cmD_norm_eq_one_iff u).mpr hu, one_mul]

theorem cmCoeff_one : cmCoeff 1 = 1 := by
  rw [← cmD_sum_re, cmD_sum_one, Zsqrtd.re_one]

theorem cmCoeff_mul {m n : ℕ} (h : m.Coprime n) : cmCoeff (m * n) = cmCoeff m * cmCoeff n := by
  rw [← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_mul h, Zsqrtd.re_mul, cmD_sum_im]
  ring

theorem cmCoeff_two_pow (j : ℕ) : cmCoeff (2 ^ (j + 1)) = 0 := by
  apply cmD_coeff_eq_zero
  rw [pow_succ]
  omega

theorem cmCoeff_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cmCoeff (p ^ (j + 2)) = cmCoeff p * cmCoeff (p ^ (j + 1)) - (p : ℤ) * cmCoeff (p ^ j) := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨w, hw⟩ := cmD_exists_mem_prime hp h1
    rw [← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_rec hp hw j,
      cmD_sum_prime hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : cmCoeff p = 0 := cmD_coeff_eq_zero (by omega)
    rw [h0, zero_mul, zero_sub, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_three hp h3 j]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

theorem cmCoeff_prime_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) : cmCoeff p = 0 := by
  have _ := hp
  apply cmD_coeff_eq_zero
  omega

theorem cmCoeff_prime_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (A B : ℤ) (hA : A % 4 = 1)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p) : cmCoeff p = 2 * A := by
  have _ := h1
  have hw : (⟨A, B⟩ : GaussianInt) ∈ cmDSet p := by
    rw [cmD_mem_set]
    refine ⟨?_, hA, hB⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  rw [← cmD_sum_re, cmD_sum_prime hp hw]
  simp only [Zsqrtd.re_add, Zsqrtd.re_star]
  ring

end OMACM

end cmD_piece

section cmE_piece

/- Additive reduction at the prime 2 of the elliptic curve y^2 = x^3 - 4x over the rationals:
  the coefficients of the L-function of Mathlib at the powers of 2 vanish.

  The helper lemmas are in the namespace OMACME, the final theorem is
  OMACM.LFunction_E4_two_pow. Outline of the proof:
  (1) the coefficient of the L-function at 2 ^ k is the coefficient of index k of the local
      power series at the place of 2 (LFunction_prime_pow);
  (2) the maximal ideal of the completed integers at the place of 2 is generated by 2
      (maximalIdeal_two, transported from the 2-adic integers of Mathlib);
  (3) over a discrete valuation ring with uniformizer 2 the equation y^2 = x^3 - 4x is minimal:
      its discriminant is 2 ^ 12 and its invariant c4 is 2 ^ 6 * 3, whereas the invariant c4 of
      an integral Weierstrass equation is a unit or a multiple of 16
      (isUnit_c₄_or_sixteen_dvd_c₄, isMinimal_of_uniformizer_two);
  (4) two minimal equations are related by a variable change whose parameter u has valuation 1
      (val_u_eq_one_of_isMinimal), so the minimal equation chosen by Mathlib has a discriminant
      and an invariant c4 of positive order as well: the reduction is neither good nor
      multiplicative and the local polynomial is 1
      (localPolynomial_eq_one_of_isMinimal, localPolynomial_two);
  (5) the inverse of the power series 1 is 1, whose coefficients of positive index vanish. -/

namespace OMACME

section PrimePowers

/- Prime power coefficients of the L-function. This section is copied from the section
  PrimePowers of the file bridge_final.lean of the same project (namespace OMABridge), which
  adapted it from the file hecke.lean of the same project (namespace OMAHecke). -/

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

/- Minimal Weierstrass equations over a discrete valuation ring. The first lemma of this section
  is the first half of the proof of the lemma exists_integral_variableChange_of_isMinimal of the
  section MinimalInvariance of the file bridge_final.lean of the same project, which adapted it
  from the first sections of the reduction file WeierstrassCurve.Affine.NumberField.weakBSD.R1
  of the same repository. The remaining lemmas of the section are new. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Two minimal Weierstrass equations of an elliptic curve over a discrete valuation ring are
  related by a variable change whose parameter `u` has valuation `1`. -/
lemma val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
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
  parameter `u` has valuation `1`, so it has the same two valuations. The comparison of the two
  minimal equations follows the proof of the lemma localPolynomial_of_isUnit_disc of the file
  bridge_final.lean of the same project. -/
theorem localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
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
      val_u_eq_one_of_isMinimal (R := R) (W := W) (C := (V.exists_isMinimal R).choose * D⁻¹)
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
lemma not_isUnit_iff_two_dvd (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (x : R) :
    ¬ IsUnit x ↔ (2 : R) ∣ x := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, h2, Ideal.mem_span_singleton]

/-- The invariant `c₄` of a Weierstrass equation over a discrete valuation ring with uniformizer
  `2` is a unit or a multiple of `16`: its order is never `2`. -/
lemma isUnit_c₄_or_sixteen_dvd_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₁ : WeierstrassCurve R) : IsUnit W₁.c₄ ∨ (16 : R) ∣ W₁.c₄ := by
  by_cases ha : IsUnit W₁.a₁
  · left
    by_contra hc
    obtain ⟨d, hd⟩ := (not_isUnit_iff_two_dvd h2 _).mp hc
    have h4 : ¬ IsUnit (W₁.a₁ ^ 4) := by
      rw [not_isUnit_iff_two_dvd h2]
      refine ⟨d - 4 * W₁.a₁ ^ 2 * W₁.a₂ - 8 * W₁.a₂ ^ 2 + 24 * W₁.a₄ + 12 * W₁.a₁ * W₁.a₃, ?_⟩
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hd
      linear_combination hd
    exact h4 (ha.pow 4)
  · right
    obtain ⟨a, ha'⟩ := (not_isUnit_iff_two_dvd h2 _).mp ha
    refine ⟨(a ^ 2 + W₁.a₂) ^ 2 - 3 * (W₁.a₄ + a * W₁.a₃), ?_⟩
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha']
    ring

/-- The Weierstrass equation `y ^ 2 = x ^ 3 - 4 x` over a discrete valuation ring with uniformizer
  `2` is minimal, and the valuations of its discriminant `2 ^ 12` and of its invariant
  `c₄ = 2 ^ 6 * 3` are smaller than `1`. Indeed a variable change with parameter `u` to another
  integral equation with a discriminant of smaller order would have `u` of positive order, hence
  of order `1` by the discriminant, and then the new invariant `c₄` would have order `2`. -/
theorem isMinimal_of_uniformizer_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    IsMinimal R ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have h2nu : ¬ IsUnit (2 : R) := (not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl
  have h2ne : (2 : R) ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field R
    rw [h2, h0]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have h3nd : ¬ (2 : R) ∣ 3 := by
    rintro ⟨c, hc⟩
    exact h2nu (IsUnit.of_mul_eq_one (c - 1) (by linear_combination -hc))
  have hΔ₀ : (⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve R).Δ = 4096 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  have hc₀ : (⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve R).c₄ = 192 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, -4, 0⟩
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
      have hΔ₁ : W₁.Δ * (2 * r') ^ 12 = 4096 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have hc₁ : W₁.c₄ * (2 * r') ^ 4 = 192 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_c₄ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.c₄ = ((C.u⁻¹ : Kˣ) : K) ^ 4 * algebraMap R K W₀.c₄ := by
          simpa only [WeierstrassCurve.baseChange, map_c₄] using h1
        rw [map_mul, map_pow, h1', hc₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h4096 : (4096 : R) ≠ 0 := by
        have h : (4096 : R) = 2 ^ 12 := by norm_num
        rw [h]
        exact pow_ne_zero 12 h2ne
      have h16 : (16 : R) ≠ 0 := by
        have h : (16 : R) = 2 ^ 4 := by norm_num
        rw [h]
        exact pow_ne_zero 4 h2ne
      have h4 : (4 : R) ≠ 0 := by
        have h : (4 : R) = 2 ^ 2 := by norm_num
        rw [h]
        exact pow_ne_zero 2 h2ne
      have hr'u : IsUnit r' := by
        have h : r' ^ 12 * W₁.Δ = 1 := by
          apply mul_left_cancel₀ h4096
          linear_combination hΔ₁
        exact (isUnit_pow_iff (by norm_num : (12 : ℕ) ≠ 0)).mp (IsUnit.of_mul_eq_one _ h)
      have hc₁' : W₁.c₄ * r' ^ 4 = 12 := by
        apply mul_left_cancel₀ h16
        linear_combination hc₁
      rcases isUnit_c₄_or_sixteen_dvd_c₄ h2 W₁ with hcu | ⟨d, hd⟩
      · have h12 : IsUnit (12 : R) := by
          rw [← hc₁']
          exact hcu.mul (hr'u.pow 4)
        exact (not_isUnit_iff_two_dvd h2 12).mpr ⟨6, by norm_num⟩ h12
      · apply h3nd
        refine ⟨2 * d * r' ^ 4, ?_⟩
        apply mul_left_cancel₀ h4
        rw [hd] at hc₁'
        linear_combination -hc₁'
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (4096 : R) ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨2048, by norm_num⟩
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (192 : R) ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨96, by norm_num⟩

end MinimalInvariance

section Rationals

open IsDedekindDomain NumberField

/-- The maximal ideal of the completed integers at a finite place of the rationals is generated
  by the corresponding prime number: transport of the same statement for the `p`-adic integers
  of Mathlib. -/
lemma maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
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
lemma maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

/-- The maximal ideal of the completed integers at the place `2` of the rationals is generated
  by `2`. -/
lemma maximalIdeal_two :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = Ideal.span {2} := by
  have h := maximalIdeal_adicCompletionIntegers_symm ⟨2, Nat.prime_two⟩
  rw [h, Nat.cast_ofNat]

/-- The local polynomial at `2` of the curve `y ^ 2 = x ^ 3 - 4 x` over the rationals is `1`:
  the reduction is additive. -/
theorem localPolynomial_two :
    ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℚ).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  obtain ⟨hmin, hΔ, hc₄⟩ := isMinimal_of_uniformizer_two (R := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) maximalIdeal_two
  have hE : (⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  have hell : ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℚ).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  refine localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄ 1 ?_
  rw [one_smul]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]

end Rationals

end OMACME

/- The final statement. The local power series at the place of 2 is the inverse of the local
  polynomial 1, that is 1, and the coefficient of the L-function at 2 ^ (j + 1) is its
  coefficient of index j + 1. -/

namespace OMACM


theorem LFunction_E4_two_pow (j : ℕ) : E4.LFunction (2 ^ (j + 1)) = 0 := by
  have h := OMACME.LFunction_prime_pow E4 ⟨2, Nat.prime_two⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [OMACME.localPolynomial_two, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end OMACM

end cmE_piece

section cmF_piece

-- The theta series attached to the elliptic curve y^2 = x^3 - 4x (work package F).
--
-- We study g(t) = sum over n of cmCoeff n * exp (-pi n t / 4), where cmCoeff n is the sum of a
-- over the pairs of integers (a, b) with a ^ 2 + b ^ 2 = n, a = 1 mod 4 and b even.
-- The series factorises as g(t) = Theta1(t) * Theta2(t), where
--   Theta1(t) = sum over k in Z of (4 k + 1) * exp (-pi (4 k + 1) ^ 2 t / 4)
--             = 4 * oddKernel (1 / 4) (4 t),
--   Theta2(t) = sum over m in Z of exp (-pi m ^ 2 t) = evenKernel 0 t,
-- with the kernels of the Hurwitz zeta files of Mathlib. The functional equations of the kernels
-- give g(1 / t) = t ^ 2 * g(t).
--
-- Main results: abs_cmCoeff_le, summable_theta, theta_functional_equation, theta_pos.
-- The names of all auxiliary declarations start with cmF_.

namespace OMACM


-- Part 1: the fibers and the bound for the coefficients.

/-- The finite set of pairs over which cmCoeff n sums. -/
noncomputable def cmF_fiber (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)

lemma cmF_coeff_eq (n : ℕ) : cmCoeff n = ∑ v ∈ cmF_fiber n, v.1 := rfl

/-- The box condition in the definition of the fiber is automatic. -/
lemma cmF_mem_fiber {n : ℕ} {v : ℤ × ℤ} :
    v ∈ cmF_fiber n ↔ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0 := by
  unfold cmF_fiber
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
lemma cmF_natAbs_fst_mem {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ cmF_fiber n) :
    v.1.natAbs ∈ Finset.Icc 1 (Nat.sqrt n) := by
  rw [cmF_mem_fiber] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  rw [Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  rw [Nat.le_sqrt]
  have h4 : (v.1.natAbs : ℤ) * v.1.natAbs ≤ n := by
    rw [Int.natAbs_mul_self']
    nlinarith [sq_nonneg v.2]
  exact_mod_cast h4

/-- The fiber has at most 2 * sqrt n elements: (a, b) is determined by |a| and the sign of b. -/
lemma cmF_card_fiber_le (n : ℕ) : (cmF_fiber n).card ≤ 2 * Nat.sqrt n := by
  have h := Finset.card_le_card_of_injOn (s := cmF_fiber n)
    (t := Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.range 2)
    (fun v : ℤ × ℤ ↦ (v.1.natAbs, if 0 ≤ v.2 then 0 else 1))
    (fun v hv ↦ by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨cmF_natAbs_fst_mem hv, ?_⟩
      split_ifs <;> norm_num)
    (by
      intro v hv w hw hvw
      simp only [Finset.mem_coe, cmF_mem_fiber] at hv hw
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

theorem abs_cmCoeff_le (n : ℕ) : |cmCoeff n| ≤ 3 * n := by
  rw [cmF_coeff_eq]
  have h1 : |∑ v ∈ cmF_fiber n, v.1| ≤ ∑ v ∈ cmF_fiber n, |v.1| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ v ∈ cmF_fiber n, |v.1| ≤ ∑ _v ∈ cmF_fiber n, (Nat.sqrt n : ℤ) := by
    apply Finset.sum_le_sum
    intro v hv
    have := cmF_natAbs_fst_mem hv
    rw [Finset.mem_Icc] at this
    have h3 : (v.1.natAbs : ℤ) ≤ Nat.sqrt n := by exact_mod_cast this.2
    rw [Int.abs_eq_natAbs]
    exact h3
  have h3 : ∑ _v ∈ cmF_fiber n, (Nat.sqrt n : ℤ) = (cmF_fiber n).card * (Nat.sqrt n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ((cmF_fiber n).card : ℤ) * (Nat.sqrt n : ℤ) ≤ 2 * n := by
    have h5 := cmF_card_fiber_le n
    have h6 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h7 : (cmF_fiber n).card * Nat.sqrt n ≤ 2 * n := by
      calc (cmF_fiber n).card * Nat.sqrt n ≤ (2 * Nat.sqrt n) * Nat.sqrt n :=
            Nat.mul_le_mul_right _ h5
        _ = 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left _ h6
    exact_mod_cast h7
  have h8 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  linarith

-- Part 2: the first theta series and the kernels at 1 / 4.

/-- The series Theta1 as a sum over the integers, in terms of the odd kernel. -/
lemma cmF_hasSum_theta1_odd {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := (HurwitzZeta.hasSum_int_oddKernel (1 / 4) (x := 16 * x) (by positivity)).mul_left 4
  refine h.congr_fun fun k ↦ ?_
  rw [show -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (16 * x) =
    -Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x by ring]
  ring

lemma cmF_sin_quarter_int (k : ℤ) :
    Real.sin (2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1) = Real.pi / 2 + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

lemma cmF_natAbs_mul_sin (k : ℤ) :
    (((4 * k + 1).natAbs : ℕ) : ℝ) *
      Real.sin (2 * Real.pi * (1 / 4) * (((4 * k + 1).natAbs : ℕ) : ℝ)) = 4 * (k : ℝ) + 1 := by
  rw [Nat.cast_natAbs]
  push_cast
  rcases abs_cases (4 * (k : ℝ) + 1) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, cmF_sin_quarter_int, mul_one]
  · rw [h, mul_neg, Real.sin_neg, cmF_sin_quarter_int]
    ring

lemma cmF_natAbs_sq_cast (k : ℤ) :
    ((((4 * k + 1).natAbs : ℕ) : ℝ)) ^ 2 = (4 * (k : ℝ) + 1) ^ 2 := by
  rw [Nat.cast_natAbs]
  push_cast
  exact sq_abs _

lemma cmF_sin_quarter_even (m : ℕ) :
    Real.sin (2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ) = m * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

/-- The series Theta1 in terms of the sine kernel: the odd naturals are the values |4 k + 1|. -/
lemma cmF_hasSum_theta1_sin {x : ℝ} (hx : 0 < x) :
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
    rw [cmF_natAbs_sq_cast, ← cmF_natAbs_mul_sin k]
    ring
  · intro n hn
    have hn2 : n % 2 = 0 := by
      by_contra hodd
      apply hn
      rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
      · exact ⟨(n / 4 : ℕ), by simp only; omega⟩
      · exact ⟨-((n / 4 : ℕ) : ℤ) - 1, by simp only; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [cmF_sin_quarter_even, mul_zero, zero_mul, zero_div]

/-- The sine kernel at 1 / 4 in terms of the odd kernel at 1 / 4. -/
lemma cmF_sinKernel_quarter {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) x =
      8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) := by
  have h := (cmF_hasSum_theta1_sin hx).unique (cmF_hasSum_theta1_odd hx)
  linarith

lemma cmF_four_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The functional equation of the odd kernel at 1 / 4. -/
lemma cmF_oddKernel_quarter_inv {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * (1 / t)) =
      t ^ (3 / 2 : ℝ) * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t) := by
  rw [HurwitzZeta.oddKernel_functional_equation, cmF_sinKernel_quarter (by positivity)]
  rw [show 16 * (1 / (4 * (1 / t))) = 4 * t by field_simp; ring]
  rw [show 4 * (1 / t) = 4 / t by ring, Real.div_rpow (by norm_num) ht.le, cmF_four_rpow]
  have h : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  field_simp

/-- The functional equation of the even kernel at 0. -/
lemma cmF_evenKernel_zero_inv {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel 0 (1 / t) = t ^ (1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 t := by
  rw [HurwitzZeta.evenKernel_functional_equation, one_div_one_div,
    ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
  rw [one_div t, Real.inv_rpow ht.le, one_div, inv_inv]

-- Part 3: the theta series as a product.

/-- The terms of the first theta series, extended by zero to all integers. -/
noncomputable def cmF_term1 (t : ℝ) (a : ℤ) : ℝ :=
  if a % 4 = 1 then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * t / 4) else 0

/-- The terms of the second theta series, extended by zero to all integers. -/
noncomputable def cmF_term2 (t : ℝ) (b : ℤ) : ℝ :=
  if b % 2 = 0 then Real.exp (-Real.pi * (b : ℝ) ^ 2 * t / 4) else 0

lemma cmF_hasSum_term1 {t : ℝ} (ht : 0 < t) :
    HasSum (cmF_term1 t) (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t)) := by
  have h := cmF_hasSum_theta1_odd (x := t / 4) (by positivity)
  rw [show 16 * (t / 4) = 4 * t by ring] at h
  have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cmF_term1 t) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro a ha
    have h4 : ¬ a % 4 = 1 := fun h4 ↦ ha ⟨a / 4, by simp only; omega⟩
    simp only [cmF_term1, if_neg h4]
  · simp only [Function.comp, cmF_term1]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cmF_hasSum_term2 {t : ℝ} (ht : 0 < t) :
    HasSum (cmF_term2 t) (HurwitzZeta.evenKernel 0 t) := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := by
    intro a b hab
    simp only at hab
    omega
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  rw [h0] at h
  refine (hinj.hasSum_iff (f := cmF_term2 t) ?_).mp (h.congr_fun fun m ↦ ?_)
  · intro b hb
    have h2 : ¬ b % 2 = 0 := fun h2 ↦ hb ⟨b / 2, by simp only; omega⟩
    simp only [cmF_term2, if_neg h2]
  · simp only [Function.comp, cmF_term2]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cmF_hasSum_prod {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ cmF_term1 t x.1 * cmF_term2 t x.2)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t) *
        HurwitzZeta.evenKernel 0 t) :=
  (cmF_hasSum_term1 ht).mul (cmF_hasSum_term2 ht)
    (summable_mul_of_summable_norm (cmF_hasSum_term1 ht).summable.norm
      (cmF_hasSum_term2 ht).summable.norm)

/-- The theta series is the product of the two one-variable theta series. -/
lemma cmF_hasSum_theta {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * t / 4))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t) *
        HurwitzZeta.evenKernel 0 t) := by
  have h := (cmF_hasSum_prod ht).tsum_fiberwise (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n})
    (fun x : ℤ × ℤ ↦ cmF_term1 t x.1 * cmF_term2 t x.2)]
  rw [tsum_eq_sum (s := cmF_fiber n)]
  · rw [cmF_coeff_eq]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [cmF_mem_fiber] at hv
    rw [Set.indicator_of_mem]
    · simp only [cmF_term1, cmF_term2, if_pos hv.2.1, if_pos hv.2.2]
      have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv.1
      rw [mul_assoc (v.1 : ℝ), ← Real.exp_add, ← h2]
      congr 2
      ring
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv.1]
      exact Int.toNat_natCast n
  · intro v hv
    rw [cmF_mem_fiber] at hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · rw [Set.indicator_of_mem hmem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have hsum : v.1 ^ 2 + v.2 ^ 2 = n := by
        have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
        omega
      by_cases h1 : v.1 % 4 = 1
      · by_cases h2 : v.2 % 2 = 0
        · exact absurd ⟨hsum, h1, h2⟩ hv
        · rw [cmF_term2, if_neg h2, mul_zero]
      · rw [cmF_term1, if_neg h1, zero_mul]
    · rw [Set.indicator_of_notMem hmem]

theorem summable_theta {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * t / 4) :=
  (cmF_hasSum_theta ht).summable

theorem theta_functional_equation {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n / (4 * t))) =
      t ^ 2 * ∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * t / 4) := by
  have h1 := (cmF_hasSum_theta (t := 1 / t) (by positivity)).tsum_eq
  have h2 := (cmF_hasSum_theta ht).tsum_eq
  have h3 : (∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n / (4 * t))) =
      ∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * (1 / t) / 4) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    field_simp
  rw [h3, h1, h2, cmF_oddKernel_quarter_inv ht, cmF_evenKernel_zero_inv ht]
  have h4 : t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_add ht]
    norm_num
  linear_combination
    (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t) *
      HurwitzZeta.evenKernel 0 t) * h4

-- Part 4: positivity.

/-- The second theta series is positive. -/
lemma cmF_evenKernel_zero_pos {t : ℝ} (ht : 0 < t) : 0 < HurwitzZeta.evenKernel 0 t := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  rw [h0] at h
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun n ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- The first theta series is positive for 1 ≤ t: pair the terms k = n and k = -(n + 1). -/
lemma cmF_theta1_pos {t : ℝ} (ht : 1 ≤ t) :
    0 < 4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * t) := by
  have h := (cmF_hasSum_theta1_odd (x := t / 4) (by positivity)).nat_add_neg_add_one
  rw [show 16 * (t / 4) = 4 * t by ring] at h
  have hterm : ∀ n : ℕ, 0 < (4 * (((n : ℤ) : ℝ)) + 1) *
      Real.exp (-Real.pi * (4 * (((n : ℤ) : ℝ)) + 1) ^ 2 * (t / 4)) +
      (4 * (((-((n : ℤ) + 1) : ℤ) : ℝ)) + 1) *
      Real.exp (-Real.pi * (4 * (((-((n : ℤ) + 1) : ℤ) : ℝ)) + 1) ^ 2 * (t / 4)) := by
    intro n
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    set y : ℝ := Real.pi * (4 * n + 2) * t with hy
    have hy6 : 6 ≤ y := by
      have h1 : (2 : ℝ) ≤ 4 * n + 2 := by linarith
      have h2 : (6 : ℝ) ≤ Real.pi * (4 * n + 2) := by nlinarith
      nlinarith
    have hexp : 3 < Real.exp y := by
      have := Real.add_one_le_exp y
      linarith
    have he : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hepos : 0 < Real.exp (-y) := Real.exp_pos _
    have he3 : 3 * Real.exp (-y) < 1 := by nlinarith
    have hE : Real.exp (-Real.pi * (4 * (-((n : ℝ) + 1)) + 1) ^ 2 * (t / 4)) =
        Real.exp (-Real.pi * (4 * (n : ℝ) + 1) ^ 2 * (t / 4)) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      rw [hy]
      ring
    rw [hE]
    have hE1 : 0 < Real.exp (-Real.pi * (4 * (n : ℝ) + 1) ^ 2 * (t / 4)) := Real.exp_pos _
    have hkey : 0 < (4 * (n : ℝ) + 1) + (4 * (-((n : ℝ) + 1)) + 1) * Real.exp (-y) := by
      nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ 1 - 3 * Real.exp (-y))]
    have := mul_pos hE1 hkey
    linarith
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun n ↦ (hterm n).le) 0 (hterm 0)

theorem theta_pos {t : ℝ} (ht : 0 < t) :
    0 < ∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * t / 4) := by
  have key : ∀ s : ℝ, 1 ≤ s →
      0 < ∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * s / 4) := by
    intro s hs
    rw [(cmF_hasSum_theta (by linarith)).tsum_eq]
    exact mul_pos (cmF_theta1_pos hs) (cmF_evenKernel_zero_pos (by linarith))
  rcases le_or_gt 1 t with h | h
  · exact key t h
  · have h1 : 1 ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      linarith
    have h2 := theta_functional_equation (t := 1 / t) (by positivity)
    have h3 : (∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n / (4 * (1 / t)))) =
        ∑' n : ℕ, (cmCoeff n : ℝ) * Real.exp (-Real.pi * n * t / 4) := by
      refine tsum_congr fun n ↦ ?_
      congr 2
      field_simp
    rw [← h3, h2]
    exact mul_pos (by positivity) (key _ h1)

end OMACM

end cmF_piece

section cmG_piece

namespace OMACM

-- Package G: Hecke's argument. Write `g t = ∑ c n * exp (-π n t / 4)` for `t > 0`.
-- The Mellin transform `Λ` of `g` is entire because of the functional equation
-- (`WeakFEPair` with `f = g`, weight `2`, root number `1`, no constant terms), it equals
-- `Γ(s) (π / 4) ^ (-s) * ∑ c n / n ^ s` wherever the Dirichlet series converges absolutely
-- (termwise integration), and `Λ 1` is the integral of the positive function `g`.
-- All names are fully qualified: no namespace is opened and nothing is defined.

/-- A summable majorant for the terms of the theta series on `[a, ∞)`, `a > 0`. -/
lemma cmG_summable_major {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 4) * n)) := by
  have h : 0 < Real.pi * a / 4 := by positivity
  exact (Real.summable_pow_mul_exp_neg_nat_mul 1 h).mul_left 3

/-- Termwise bound for `t ≥ a`. -/
lemma cmG_norm_term_le {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {a t : ℝ} (hat : a ≤ t)
    (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t / 4)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 4) * n)) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-Real.pi * n * t / 4) ≤ Real.exp (-(Real.pi * a / 4) * n) := by
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    nlinarith [mul_nonneg (mul_nonneg hpi.le h0) (sub_nonneg.mpr hat)]
  calc |c n| * Real.exp (-Real.pi * n * t / 4)
      ≤ (3 * n) * Real.exp (-(Real.pi * a / 4) * n) := by
        gcongr
        exact hbound n
    _ = 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a / 4) * n)) := by ring

/-- The theta series converges for every `t > 0`. -/
lemma cmG_summable_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => c n * Real.exp (-Real.pi * n * t / 4) :=
  Summable.of_norm_bounded (cmG_summable_major ht) (cmG_norm_term_le hbound le_rfl)

/-- The theta series is continuous on the positive reals (Weierstrass test on `(x / 2, ∞)`). -/
lemma cmG_continuousOn_theta {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4))
      (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hmem : Set.Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (by linarith)
  have hc : ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4))
      (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (cmG_summable_major (half_pos hx0)) ?_
    · fun_prop
    · intro n t ht
      exact cmG_norm_term_le hbound (le_of_lt ht) n
  exact (hc.continuousAt hmem).continuousWithinAt

/-- Termwise bound for `t ≥ 1`, exhibiting the exponential decay in `t`: for `n ≥ 1` and
`t ≥ 1` one has `n / 2 + t / 2 ≤ n * t`, and the term with `n = 0` vanishes. -/
lemma cmG_norm_term_le_exp {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 1 ≤ t)
    (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t / 4)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2) / 4) * n)) *
        Real.exp (-(Real.pi / 8) * t) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : |c 0| ≤ 0 := by simpa using hbound 0
    have h1 : |c 0| = 0 := le_antisymm h0 (abs_nonneg _)
    simp [h1]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-Real.pi * n * t / 4) ≤
        Real.exp (-(Real.pi * (1 / 2) / 4) * n) * Real.exp (-(Real.pi / 8) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpi := Real.pi_pos
      have key : (n : ℝ) / 2 + t / 2 ≤ n * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key hpi.le]
    calc |c n| * Real.exp (-Real.pi * n * t / 4)
        ≤ (3 * n) * (Real.exp (-(Real.pi * (1 / 2) / 4) * n) * Real.exp (-(Real.pi / 8) * t)) := by
          gcongr
          exact hbound n
      _ = _ := by ring

/-- Exponential decay of the theta series at infinity. -/
lemma cmG_theta_bound {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)‖ ≤ C * Real.exp (-(Real.pi / 8) * t) := by
  refine ⟨∑' n : ℕ, 3 * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2) / 4) * n)), fun t ht => ?_⟩
  have hs := (cmG_summable_major (a := 1 / 2) (by norm_num)).hasSum.mul_right
    (Real.exp (-(Real.pi / 8) * t))
  exact tsum_of_norm_bounded hs (cmG_norm_term_le_exp hbound ht)

/-- The theta series decays faster than any power at infinity. -/
lemma cmG_theta_isBigO {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ))
      (fun t : ℝ => t ^ r) := by
  obtain ⟨C, hC⟩ := cmG_theta_bound hbound
  have h1 : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ))
      (fun t : ℝ => Real.exp (-(Real.pi / 8) * t)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC t ht
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

/-- The functional equation `θ (1 / x) = x ^ 2 * θ x`. -/
lemma cmG_theta_fe {c : ℕ → ℝ}
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (4 * t))) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, c n * Real.exp (-Real.pi * n * (1 / x) / 4)) =
      x ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * x / 4) := by
  rw [← hFE x hx]
  refine tsum_congr fun n => ?_
  congr 2
  field_simp

/-- Hecke: a continuous function on the positive reals with rapid decay at infinity and
a weight two functional equation has an entire, everywhere convergent Mellin transform. -/
lemma cmG_mellin_entire_of_fe {F : ℝ → ℂ} (hcont : ContinuousOn F (Set.Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → F (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * F x)
    (htop : ∀ r : ℝ, Asymptotics.IsBigO Filter.atTop F (fun x : ℝ => x ^ r)) :
    Differentiable ℂ (mellin F) ∧ ∀ s : ℂ, MellinConvergent F s := by
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := 1
      f₀ := 0
      g₀ := 0
      hf_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hg_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hk := two_pos
      hε := one_ne_zero
      h_feq := fun x hx => by simpa using hfe x hx
      hf_top := fun r => by simpa using htop r
      hg_top := fun r => by simpa using htop r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · have h := hP.differentiable_Λ
    rw [hP.Λ_eq] at h
    exact h
  · exact (hP.hasMellin s).1

/-- The Mellin transform of the theta series is entire and everywhere convergent. -/
lemma cmG_mellin_theta_entire {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (4 * t))) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)) :
    Differentiable ℂ
        (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ))) ∧
      ∀ s : ℂ, MellinConvergent
        (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) s :=
  cmG_mellin_entire_of_fe
    (F := fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (cmG_continuousOn_theta hbound))
    (fun x hx => by rw [cmG_theta_fe hFE hx, Real.rpow_two, Complex.ofReal_mul])
    (cmG_theta_isBigO hbound)

/-- For `Re s > 0` and an absolutely convergent Dirichlet series, the Mellin transform of the
theta series is the Dirichlet series times `Γ(s) (π / 4) ^ (-s)` (termwise integration). -/
lemma cmG_mellin_theta_eq {c : ℕ → ℝ} (hc0 : c 0 = 0) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) s =
      Complex.Gamma s * ((Real.pi / 4 : ℝ) : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4c : ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi4.ne'
  -- the Mellin transform as a sum
  have hmel : HasSum (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((Real.pi / 4 * n : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin (a := fun n : ℕ => (c n : ℂ)) (p := fun n : ℕ => Real.pi / 4 * n)
      (fun n => ?_) hs (fun t ht => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · left
        simp [hc0]
      · right
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
    · have h := Complex.hasSum_ofReal.mpr (cmG_summable_theta hbound (Set.mem_Ioi.mp ht)).hasSum
      have hfun : (fun n : ℕ => ((c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) =
          fun n : ℕ => (c n : ℂ) * ((Real.exp (-(Real.pi / 4 * n) * t) : ℝ) : ℂ) := by
        funext n
        rw [Complex.ofReal_mul]
        congr 3
        ring
      rw [hfun] at h
      exact h
    · have h2 := hsum.norm.mul_left ((Real.pi / 4) ^ (-s.re))
      refine h2.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hc0]
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn0 _
        have h2 : (0 : ℝ) < (Real.pi / 4) ^ s.re := Real.rpow_pos_of_pos hpi4 _
        rw [if_neg hn.ne', Real.mul_rpow hpi4.le (Nat.cast_nonneg n), Real.rpow_neg hpi4.le]
        field_simp
  -- the Dirichlet series
  have hL : HasSum (fun n : ℕ => Complex.Gamma s * ((Real.pi / 4 : ℝ) : ℂ) ^ (-s) *
      LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n)
      (Complex.Gamma s * ((Real.pi / 4 : ℝ) : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s) :=
    hsum.hasSum.mul_left _
  have hfun : (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((Real.pi / 4 * n : ℝ) : ℂ) ^ s) =
      fun n : ℕ => Complex.Gamma s * ((Real.pi / 4 : ℝ) : ℂ) ^ (-s) *
        LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 : ((n : ℕ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      have h2 : ((Real.pi / 4 : ℝ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hpi4c h.1
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hpi4.le (Nat.cast_nonneg n), Complex.cpow_neg,
        Complex.ofReal_natCast]
      field_simp
  rw [hfun] at hmel
  exact hmel.unique hL

/-- The Mellin transform of the theta series at `s = 1` is the integral of a positive
function, hence it does not vanish. -/
lemma cmG_mellin_theta_one_ne_zero {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (4 * t))) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4))
    (hpos : ∀ t : ℝ, 0 < t → 0 < ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) 1 ≠ 0 := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ))
      (Set.Ioi 0) := by
    have h := (cmG_mellin_theta_entire hbound hFE).2 1
    unfold MellinConvergent at h
    simp only [sub_self, Complex.cpow_zero, one_smul] at h
    exact h
  have hintR : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)) (Set.Ioi 0) := by
    have h := hint.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  have hposint : 0 < ∫ t in Set.Ioi 0, ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hintR]
    · have hsupp : Function.support
          (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4)) ∩ Set.Ioi 0 =
            Set.Ioi 0 := by
        apply Set.inter_eq_right.mpr
        intro t ht
        exact (hpos t ht).ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => (hpos t ht).le)
  have hmel :
      mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) 1 =
        ((∫ t in Set.Ioi 0, ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ) := by
    unfold mellin
    simp only [sub_self, Complex.cpow_zero, one_smul]
    exact integral_ofReal
  rw [hmel]
  exact Complex.ofReal_ne_zero.mpr hposint.ne'

/-- **Hecke's argument.** If the theta-type series `g t = ∑ c n * exp (-π n t / 4)` satisfies
`g (1 / t) = t ^ 2 * g t` and is positive, then the Dirichlet series `∑ c n / n ^ s` extends to
an entire function `L` with `L 1 ≠ 0`. Here `L s = Λ s * (π / 4) ^ s / Γ s`, where `Λ` is the
Mellin transform of `g`. -/
theorem exists_entire_of_theta_fe (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-Real.pi * n / (4 * t))) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4))
    (hpos : ∀ t : ℝ, 0 < t → 0 < ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4))
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n : ℕ ↦ (c n : ℂ)) s) ∧ L 1 ≠ 0 := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4c : ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi4.ne'
  refine ⟨fun s =>
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) s *
      ((Real.pi / 4 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹, ?_, ?_, ?_⟩
  · -- `L` is entire
    exact ((cmG_mellin_theta_entire hbound hFE).1.mul
      (differentiable_id.const_cpow (Or.inl hpi4c))).mul Complex.differentiable_one_div_Gamma
  · -- `L` is the Dirichlet series on the half-plane of absolute convergence
    intro s hs
    have hs0 : 0 < s.re := by linarith
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hpow : ((Real.pi / 4 : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hpi4c h.1
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) s *
      ((Real.pi / 4 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹ = _
    rw [cmG_mellin_theta_eq hc0 hbound hs0 (hsum s hs), Complex.cpow_neg]
    field_simp
  · -- the value at `1`
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t / 4) : ℝ) : ℂ)) 1 *
      ((Real.pi / 4 : ℝ) : ℂ) ^ (1 : ℂ) * (Complex.Gamma 1)⁻¹ ≠ 0
    rw [Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
    exact mul_ne_zero (cmG_mellin_theta_one_ne_zero hbound hFE hpos) hpi4c

end OMACM

end cmG_piece

section cmH_piece

namespace OMACM


/-! Absolute convergence of the Dirichlet series of `cmCoeff` on the half plane `3 / 2 < s.re`.

  Write `σ = s.re`. The norm of the `n`-th term is `|cmCoeff n| / n ^ σ`, which is at most the
  sum of `|a| / n ^ σ` over the pairs `(a, b)` with `a ^ 2 + b ^ 2 = n`. Each summand is at most
  `(max |a| |b|) ^ (-(2 * σ - 1))`, and the lattice sum of `(max |a| |b|) ^ (-k)` over all pairs
  of integers converges for `2 < k`. The fibers of `(a, b) ↦ a ^ 2 + b ^ 2` are pairwise
  disjoint, so the sums over the fibers form a summable family indexed by `n`. -/

/-- The lattice sum of the sup norm to the power `-k` over the pairs of integers converges
  for `2 < k`. -/
lemma cmH_summable_lattice {k : ℝ} (hk : 2 < k) :
    Summable (fun v : ℤ × ℤ ↦ ‖![v.1, v.2]‖ ^ (-k)) :=
  ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr (EisensteinSeries.summable_one_div_norm_rpow hk)

/-- The square of the sup norm of a pair of integers is at most the sum of the two squares. -/
lemma cmH_norm_sq_le (a b : ℤ) : ‖![a, b]‖ ^ 2 ≤ ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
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

/-- The pointwise bound: if `a ^ 2 + b ^ 2 = n` then `|a| / n ^ σ` is at most the sup norm of
  `(a, b)` to the power `-(2 * σ - 1)`. -/
lemma cmH_abs_div_le {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    ((|a| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤ ‖![a, b]‖ ^ (-(2 * σ - 1)) := by
  have hM0 : 0 ≤ ‖![a, b]‖ := norm_nonneg _
  have haM : ((|a| : ℤ) : ℝ) ≤ ‖![a, b]‖ := EisensteinSeries.abs_le_left_of_norm b a
  have hM2 : ‖![a, b]‖ ^ 2 ≤ (n : ℝ) := by
    have h2 := cmH_norm_sq_le a b
    rw [h] at h2
    exact_mod_cast h2
  rcases hM0.eq_or_lt with hM | hM
  · -- the sup norm vanishes, so the left-hand side is nonpositive
    have ha0 : ((|a| : ℤ) : ℝ) ≤ 0 := by rw [hM]; exact haM
    exact (div_nonpos_of_nonpos_of_nonneg ha0 (Real.rpow_nonneg (Nat.cast_nonneg n) σ)).trans
      (Real.rpow_nonneg hM0 _)
  · -- the sup norm `M` is positive: `|a| / n ^ σ ≤ M / (M ^ 2) ^ σ = M ^ (1 - 2 * σ)`
    have hpow : ‖![a, b]‖ ^ (2 * σ) ≤ (n : ℝ) ^ σ := by
      rw [Real.rpow_mul hM0, Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) hM2 hσ
    have hpos : 0 < ‖![a, b]‖ ^ (2 * σ) := Real.rpow_pos_of_pos hM _
    have hEq : ‖![a, b]‖ ^ (-(2 * σ - 1)) = ‖![a, b]‖ / ‖![a, b]‖ ^ (2 * σ) := by
      rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hM, Real.rpow_one]
    rw [hEq]
    exact div_le_div₀ hM0 haM hpos hpow

/-- The bound for a finite sum over pairs in the fiber of `(a, b) ↦ a ^ 2 + b ^ 2` over `n`. -/
lemma cmH_abs_sum_div_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    ((|∑ v ∈ S, v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤ ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) := by
  have h1 : ((|∑ v ∈ S, v.1| : ℤ) : ℝ) ≤ ∑ v ∈ S, ((|v.1| : ℤ) : ℝ) := by
    rw [← Int.cast_sum, Int.cast_le]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ((|∑ v ∈ S, v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ
      ≤ (∑ v ∈ S, ((|v.1| : ℤ) : ℝ)) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = ∑ v ∈ S, ((|v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ := Finset.sum_div _ _ _
    _ ≤ ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) :=
        Finset.sum_le_sum (fun v hv ↦ cmH_abs_div_le hσ (hS v hv))

/-- Sums over finite subsets of the fibers of `(a, b) ↦ a ^ 2 + b ^ 2` of the sup norm to the
  power `-k` form a summable family for `2 < k`. -/
lemma cmH_summable_fiber_sums {k : ℝ} (hk : 2 < k) (S : ℕ → Finset (ℤ × ℤ))
    (hS : ∀ n, ∀ v ∈ S n, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    Summable (fun n : ℕ ↦ ∑ v ∈ S n, ‖![v.1, v.2]‖ ^ (-k)) := by
  have hG := cmH_summable_lattice hk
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

/-- The pairs in the index set of the sum defining `cmCoeff n` satisfy `a ^ 2 + b ^ 2 = n`. -/
lemma cmH_mem_filter (n : ℕ) :
    ∀ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
      (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0),
      v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) :=
  fun _ hv ↦ (Finset.mem_filter.mp hv).2.1

theorem lseriesSummable_cmCoeff {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cmCoeff n : ℤ) : ℂ)) s := by
  have hσ : 0 ≤ s.re := by linarith
  have hk : (2 : ℝ) < 2 * s.re - 1 := by linarith
  refine Summable.of_norm_bounded (cmH_summable_fiber_sums hk _ cmH_mem_filter) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact Finset.sum_nonneg (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  · rw [Complex.norm_intCast, ← Int.cast_abs]
    exact cmH_abs_sum_div_le hσ _ (cmH_mem_filter n)

end OMACM

end cmH_piece

namespace OMACM

/-! ### Glue and final assembly (coordinator) -/

theorem cmCoeff_zero : cmCoeff 0 = 0 := by
  unfold cmCoeff
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨-, h, h4, -⟩ := Finset.mem_filter.mp hv
  have h0 : v.1 = 0 := by
    have h' : v.1 ^ 2 + v.2 ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  rw [h0] at h4
  norm_num at h4

theorem W4_map_eq : W4.map (Int.castRingHom ℚ) = E4 := by
  ext <;> simp [W4]

theorem W4_Δ : W4.Δ = 4096 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem not_dvd_W4_Δ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ W4.Δ := by
  rw [W4_Δ]
  intro h
  have h' : p ∣ 2 ^ 12 := by
    have : (p : ℤ) ∣ ((2 ^ 12 : ℕ) : ℤ) := by simpa using h
    exact Int.natCast_dvd_natCast.mp this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))

/-- The coefficient of the L-function of `E4` at an odd prime. -/
theorem LFunction_E4_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : E4.LFunction p = cmCoeff p := by
  haveI := isElliptic_E4
  haveI : Fact p.Prime := ⟨hp⟩
  have hb := (OMAAE.bridge E4 W4 1 (by rw [one_smul, W4_map_eq]) p hp (not_dvd_W4_Δ hp hp2)).1
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 := hp.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exact absurd ((h2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm hp2
      · exact h
    omega
  rcases hmod with h1 | h3
  · obtain ⟨A, B, hAB, hN⟩ := (card_point_mod p hp2).2 h1
    have h8 := card_point_mod_eight p h1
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
    rw [hb, hN, cmCoeff_prime_one hp h1 A B hA4 hB2 hAB]
    ring
  · have hN := (card_point_mod p hp2).1 h3
    rw [hb, hN, cmCoeff_prime_three hp h3]
    push_cast
    ring

/-- The coefficients of the L-function of `E4` are the theta coefficients. -/
theorem LFunction_E4_eq (n : ℕ) : E4.LFunction n = cmCoeff n := by
  haveI := isElliptic_E4
  have hmult := OMAHecke.isMultiplicative_LFunction (E4 : WeierstrassCurve ℚ)
  have hg : ArithmeticFunction.IsMultiplicative (⟨cmCoeff, cmCoeff_zero⟩ : ArithmeticFunction ℤ) :=
    ⟨cmCoeff_one, fun {m n} h ↦ cmCoeff_mul h⟩
  have key : (E4.LFunction : ArithmeticFunction ℤ) = ⟨cmCoeff, cmCoeff_zero⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hp
    show E4.LFunction (p ^ i) = cmCoeff (p ^ i)
    by_cases hp2 : p = 2
    · subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, cmCoeff_one]
      · rw [LFunction_E4_two_pow, cmCoeff_two_pow]
    · have hrec := (OMAAE.bridge E4 W4 1 (by rw [one_smul, W4_map_eq]) p hp (not_dvd_W4_Δ hp hp2)).2
      induction i using Nat.twoStepInduction with
      | zero => rw [pow_zero, hmult.map_one, cmCoeff_one]
      | one => rw [pow_one, LFunction_E4_prime hp hp2]
      | more j ih0 ih1 =>
        rw [hrec j, cmCoeff_prime_pow hp hp2 j, ih0, ih1, LFunction_E4_prime hp hp2]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f n) key

/-- **The weak Birch and Swinnerton-Dyer conjecture holds for the curve `y² = x³ - 4x`.** -/
theorem weakBSD_E4 : WeierstrassCurve.Affine.NumberField.WeakBSD E4 := by
  obtain ⟨L, hLdiff, hLeq, hL1⟩ := exists_entire_of_theta_fe (fun n : ℕ ↦ (cmCoeff n : ℝ))
    (by rw [cmCoeff_zero, Int.cast_zero])
    (fun n ↦ by
      have h := abs_cmCoeff_le n
      have h' : ((|cmCoeff n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
      simpa using h')
    (fun t ht ↦ theta_functional_equation ht) (fun t ht ↦ theta_pos ht)
    (fun s hs ↦ by
      have h := lseriesSummable_cmCoeff hs
      have e : (fun n : ℕ ↦ (((cmCoeff n : ℝ)) : ℂ)) = fun n : ℕ ↦ ((cmCoeff n : ℤ) : ℂ) := by
        funext n
        simp
      rw [e]
      exact h)
  refine ⟨L, ⟨fun z ↦ (hLdiff.analyticAt z).meromorphicAt, fun s hs ↦ ?_⟩, ?_⟩
  · rw [hLeq s hs]
    show LSeries (fun n : ℕ ↦ (((cmCoeff n : ℝ)) : ℂ)) s = LSeries ((↑) ∘ E4.LFunction) s
    congr 1
    funext n
    simp [LFunction_E4_eq]
  · rw [finrank_point_E4, (hLdiff.analyticAt 1).meromorphicOrderAt_eq,
      (hLdiff.analyticAt 1).analyticOrderAt_eq_zero.mpr hL1]
    rfl

end OMACM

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
  exact MeasureTheory.setIntegral_mono_on
    (MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne) hf measurableSet_Ioc h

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

/-- If `|c n| ≤ 3 * n` then `|c n * J n| ≤ (3 / κ ^ 2) * x ^ n / n`, for `1 ≤ n`. -/
lemma cm2Ib_abs_term_le_of_bound {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {n : ℕ}
    (hn : 1 ≤ n) :
    |c n * cm2Ib_J n| ≤ 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ n / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 := cm2Ib_x_pos
  rw [abs_mul, abs_of_nonneg (cm2Ib_J_nonneg n)]
  calc |c n| * cm2Ib_J n
      ≤ (3 * n) * (Real.exp (-(Real.pi / 8)) ^ n / ((Real.pi / 8) ^ 2 * (n : ℝ) ^ 2)) :=
        mul_le_mul (hbound n) (cm2Ib_J_le hn) (cm2Ib_J_nonneg n) (by positivity)
    _ = 3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ n / n) := by
        field_simp

/-- If `|c n| ≤ 3 * n` then the series `∑ c n * J n` converges absolutely. -/
lemma cm2Ib_summable_of_bound {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    Summable fun n : ℕ ↦ c n * cm2Ib_J n := by
  have hx0 := cm2Ib_x_pos
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hx0.le cm2Ib_x_lt_one).mul_left (3 / (Real.pi / 8) ^ 2))
    fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : c 0 = 0 := by
      have h := hbound 0
      rw [Nat.cast_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    rw [h0, zero_mul, norm_zero]
    positivity
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs]
    refine (cm2Ib_abs_term_le_of_bound hbound hn).trans ?_
    gcongr
    exact div_le_self (by positivity) hn1

/-- The general term is at most `(3 / κ ^ 2) * x ^ n / n` in absolute value, for `1 ≤ n`. -/
lemma cm2Ib_abs_term_le {n : ℕ} (hn : 1 ≤ n) :
    |(cm2Coeff n : ℝ) * cm2Ib_J n| ≤
      3 / (Real.pi / 8) ^ 2 * (Real.exp (-(Real.pi / 8)) ^ n / n) :=
  cm2Ib_abs_term_le_of_bound (c := fun n : ℕ ↦ (cm2Coeff n : ℝ)) cm2Ib_abs_coeff_le hn

/-- The series `∑ cm2Coeff n * J n` converges absolutely. -/
lemma cm2Ib_summable : Summable fun n : ℕ ↦ (cm2Coeff n : ℝ) * cm2Ib_J n :=
  cm2Ib_summable_of_bound (c := fun n : ℕ ↦ (cm2Coeff n : ℝ)) cm2Ib_abs_coeff_le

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

/-- **I2b.** The series `∑ cm2Coeff n * ∫ t in (1, ∞), exp (-π n t / 8) * log t` is positive.
Up to a positive factor, it is the derivative at `1` of the completed L-function of
`y² = x³ - 2x`. -/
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

namespace OMACM8

/-- `y² = x³ - x` (D = 1), conductor 32, rank 0. -/
abbrev E1 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -1, 0⟩
/-- `y² = x³ + x` (D = -1), conductor 64, rank 0. -/
abbrev En1 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 1, 0⟩
/-- `y² = x³ + 2x` (D = -2), conductor 256, rank 0. -/
abbrev En2 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 2, 0⟩
/-- `y² = x³ + 4x` (D = -4), conductor 32, rank 0. -/
abbrev En4 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 4, 0⟩
/-- `y² = x³ - 8x` (D = 8), conductor 256, rank 0. -/
abbrev E8 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -8, 0⟩
/-- `y² = x³ + 8x` (D = -8), conductor 256, rank 1. -/
abbrev En8 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 8, 0⟩

/-- The same equations over the integers. -/
abbrev W1 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩
abbrev Wn1 : WeierstrassCurve ℤ := ⟨0, 0, 0, 1, 0⟩
abbrev Wn2 : WeierstrassCurve ℤ := ⟨0, 0, 0, 2, 0⟩
abbrev Wn4 : WeierstrassCurve ℤ := ⟨0, 0, 0, 4, 0⟩
abbrev W8 : WeierstrassCurve ℤ := ⟨0, 0, 0, -8, 0⟩
abbrev Wn8 : WeierstrassCurve ℤ := ⟨0, 0, 0, 8, 0⟩

/-- The quadratic character of conductor 8 (the Kronecker symbol `(2 / n)`), with integer values. -/
def chi8Z (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

/-- The coefficients of the curves D = 1 and D = -4: the twist of `OMACM.cmCoeff`. -/
noncomputable def cmTw (n : ℕ) : ℤ := chi8Z n * OMACM.cmCoeff n

/-- The coefficients of the curves D = -2 and D = 8: the twist of `OMACM2.cm2Coeff`. -/
noncomputable def cm2Tw (n : ℕ) : ℤ := chi8Z n * OMACM2.cm2Coeff n

end OMACM8

section cm8R1_piece

namespace OMACM8

/-! Work package cm8R1: the group of rational points of the curve `y² = x³ - x` has rank zero.

The two results of this file are

* `OMACM8.isElliptic_E1`: the curve is elliptic, its discriminant being `64`;
* `OMACM8.finrank_point_E1`: its group `Γ` of rational points has rank zero.

The proof of the second statement is a complete 2-descent with the library `OMAMW`. Let
`f = X³ - X`, `A = ℚ[X] / (f)`, and let `μ : Γ → Aˣ / squares` be the 2-descent homomorphism of the
library, whose kernel is `2Γ` (`WeierstrassCurve.Affine.ker_μ_eq`).

* The root `0` of `f` splits `A` as `ℚ × A'` with `A' = ℚ[X] / (X² - 1)`
  (`WeierstrassCurve.Affine.equivProdA'`). Composing `μ` with the two projections gives
  `cm8R1_pi1 : Γ → ℚˣ / squares` and `cm8R1_pi2 : Γ → A'ˣ / squares`, and a point at which both
  are trivial is in the kernel of `μ` (`cm8R1_mu_eq_one`).
* `cm8R1_pi1` takes at most two values, `1` and its value at `T = (0, 0)` (`cm8R1_pi1_mem`).
  Indeed its value at `(x, y)` with `y ≠ 0` is the class of `x`, and `x` is, up to sign, a square
  (`cm8R1_x_class`: write `x = a / b` in lowest terms; then `a b (a² - b²)` is a square and `a b`
  is coprime to `a² - b²`). Its values at `(0, 0)`, `(1, 0)`, `(-1, 0)` are the classes of
  `-1`, `1`, `-1`.
* On the kernel of `cm8R1_pi1`, `cm8R1_pi2` takes at most two values, `1` and the class of `2`
  (`cm8R1_pi2_mem`). Indeed let `(x, y)` be a point with `y ≠ 0` and `x = u²`, and put
  `t = y / u + u²`. Then `t² + 1 = 2 t x`, hence `2 t (x - θ) = (t - θ)²` in `A'`, where `θ` is
  the class of `X` (`cm8R1_key_identity`), so that the value at `(x, y)` is the class of the
  rational number `2 t`. Moreover `t > 0` and `t (2 t² + 2) = (2 t u)²`, so that `t` is a square
  or twice a square (`cm8R1_t_class`). The value at `(1, 0)` is the class of
  `1 - X + (X² + X) ≡ 2`, and `(0, 0)`, `(-1, 0)` are not in the kernel of `cm8R1_pi1`.
* Hence `(cm8R1_pi1, cm8R1_pi2)` takes at most four values and `2Γ` has index at most `4`
  (`cm8R1_index_le`).
* The points killed by `2` are `0`, `(0, 0)`, `(1, 0)`, `(-1, 0)` (`cm8R1_card_ker`), and the
  Mordell-Weil theorem gives `index = 2 ^ rank * 4` (`AddSubgroup.index_range_nsmul_of_fg`).
  Hence the rank is `0`.
-/


-- The discriminant of `E1` is `64 = 2 ^ 6`. (An ordinary comment on purpose: if an assembly script
-- removes the line `abbrev E1 ...` but not its docstring, that docstring lands on this lemma.)
lemma cm8R1_discr_E1 : E1.Δ = 64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `E1` is elliptic: its discriminant `64` is a unit of the rationals. -/
theorem isElliptic_E1 : E1.IsElliptic :=
  ⟨by rw [cm8R1_discr_E1]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-! ### Classes of units modulo squares -/

/-- Two units whose product is a square have the same class modulo squares. -/
lemma cm8R1_unit_eq_unit {α : Type*} [CommMonoid α] {a b : α} (ha : IsUnit a) (hb : IsUnit b)
    (z : α) (h : a * b = z ^ 2) : (ha.unit : Units.modPow α 2) = hb.unit := by
  have h1 : (ha.unit : Units.modPow α 2) * hb.unit = 1 := by
    rw [← QuotientGroup.mk_mul, ← IsUnit.unit_mul, Units.modPow.unit_eq_one_iff]
    exact ⟨z, h.symm⟩
  have h2 : (hb.unit : Units.modPow α 2) * hb.unit = 1 := by
    rw [← sq, Units.modPow.pow_eq_one]
  exact mul_right_cancel (h1.trans h2.symm)

/-- The class of a unit modulo squares depends only on the unit. -/
lemma cm8R1_unit_congr {α : Type*} [CommMonoid α] {a b : α} (h : a = b) (ha : IsUnit a)
    (hb : IsUnit b) : (ha.unit : Units.modPow α 2) = hb.unit := by
  subst h
  rfl

/-- A class modulo squares in a product of two monoids is trivial as soon as its two components
are trivial. -/
lemma cm8R1_modPow_eq_one_of_prod {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommMonoid T]
    (e : R ≃* S × T) (m : Units.modPow R 2)
    (h1 : Units.modPow.map ((MonoidHom.fst S T).comp e.toMonoidHom) 2 m = 1)
    (h2 : Units.modPow.map ((MonoidHom.snd S T).comp e.toMonoidHom) 2 m = 1) : m = 1 := by
  induction m using QuotientGroup.induction_on with
  | H u =>
    rw [Units.modPow.map_mk, Units.modPow.mk_eq_one_iff_isSquare] at h1 h2
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    rw [Units.modPow.mk_eq_one_iff_isSquare]
    refine ⟨e.symm (s, t), e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply]
    exact Prod.ext hs ht

/-- The kernel of a homomorphism that takes at most four values has index at most `4`. -/
lemma cm8R1_index_ker_le_four {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b c d : H)
    (h : ∀ g : G, φ g = a ∨ φ g = b ∨ φ g = c ∨ φ g = d) :
    0 < φ.ker.index ∧ φ.ker.index ≤ 4 := by
  have hsub : (φ.range : Set H) ⊆ {a, b, c, d} := by
    rintro _ ⟨g, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h g
  have hfin : ({a, b, c, d} : Set H).Finite := Set.toFinite _
  have hcard : Nat.card φ.range = (φ.range : Set H).ncard := rfl
  rw [Subgroup.index_ker, hcard]
  refine ⟨(Set.ncard_pos (hfin.subset hsub)).mpr ⟨1, one_mem _⟩,
    (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  have h1 := Set.ncard_insert_le a ({b, c, d} : Set H)
  have h2 := Set.ncard_insert_le b ({c, d} : Set H)
  have h3 := Set.ncard_insert_le c ({d} : Set H)
  have h4 := Set.ncard_singleton d
  omega

/-! ### Elementary number theory -/

/-- A rational number whose square is an integer is an integer. -/
lemma cm8R1_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- Clearing denominators: if `x * (α * x ^ 2 + β)` is a rational square and `x = a / b` in lowest
terms, then `a * b * (α * a ^ 2 + β * b ^ 2)` is the square of an integer. -/
lemma cm8R1_clear_den {α β : ℤ} {x z : ℚ} (h : z ^ 2 = x * (α * x ^ 2 + β)) :
    ∃ c : ℤ, x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
  have key : (z * (x.den : ℚ) ^ 2) ^ 2 =
      ((x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num x]
    linear_combination ((x.den : ℚ) ^ 4) * h
  obtain ⟨c, hc⟩ := cm8R1_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  exact ⟨c, by exact_mod_cast key.symm⟩

/-- Back from integers to rationals: if `x = a / b` in lowest terms and `a * b = k * s ^ 2`, then
`x = k * (s / b) ^ 2`. -/
lemma cm8R1_eq_of_num_mul_den {x : ℚ} {k s : ℤ} (h : x.num * (x.den : ℤ) = k * s ^ 2) :
    x = k * ((s : ℚ) / x.den) ^ 2 := by
  have hb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have h' : (x.num : ℚ) * x.den = k * s ^ 2 := by exact_mod_cast h
  rw [← Rat.mul_den_eq_num x] at h'
  field_simp
  linear_combination h'

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then `m` is, up to sign, a square or twice a square. -/
lemma cm8R1_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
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
lemma cm8R1_int_class_of_coprime {α β a b c : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) (hab : IsCoprime a b)
    (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ s : ℤ, a * b = s ^ 2 ∨ a * b = -s ^ 2 ∨ a * b = 2 * s ^ 2 ∨ a * b = -(2 * s ^ 2) := by
  refine cm8R1_int_sq_class h fun p hp hpm hpn ↦ ?_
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

/-- The `x`-coordinate of a rational solution of `y² = x³ - x` is, up to sign, a square: with
`x = a / b` in lowest terms, `a * b * (a ^ 2 - b ^ 2)` is a square and `a * b` is coprime to
`a ^ 2 - b ^ 2`. -/
lemma cm8R1_x_class {x y : ℚ} (h : y ^ 2 = x ^ 3 - x) : ∃ u : ℚ, x = u ^ 2 ∨ x = -u ^ 2 := by
  obtain ⟨c, hc⟩ := cm8R1_clear_den (α := 1) (β := -1) (x := x) (z := y)
    (by push_cast; linear_combination h)
  have hab : IsCoprime x.num (x.den : ℤ) := x.isCoprime_num_den
  have h1 : IsCoprime x.num (1 * x.num ^ 2 + -1 * (x.den : ℤ) ^ 2) := by
    have h0 := (hab.pow_right (n := 2)).neg_right.add_mul_left_right x.num
    have e : 1 * x.num ^ 2 + -1 * (x.den : ℤ) ^ 2 = -(x.den : ℤ) ^ 2 + x.num * x.num := by ring
    rw [e]
    exact h0
  have h2 : IsCoprime (x.den : ℤ) (1 * x.num ^ 2 + -1 * (x.den : ℤ) ^ 2) := by
    have h0 := (hab.symm.pow_right (n := 2)).add_mul_left_right (-(x.den : ℤ))
    have e : 1 * x.num ^ 2 + -1 * (x.den : ℤ) ^ 2 = x.num ^ 2 + (x.den : ℤ) * -(x.den : ℤ) := by
      ring
    rw [e]
    exact h0
  obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime (h1.mul_left h2) hc
  · refine ⟨s / x.den, Or.inl ?_⟩
    have h3 := cm8R1_eq_of_num_mul_den (x := x) (k := 1) (s := s) (by rw [hs]; ring)
    refine h3.trans ?_
    push_cast
    ring
  · refine ⟨s / x.den, Or.inr ?_⟩
    have h3 := cm8R1_eq_of_num_mul_den (x := x) (k := -1) (s := s) (by rw [hs]; ring)
    refine h3.trans ?_
    push_cast
    ring

/-- A positive rational number `t` such that `t * (2 * t ^ 2 + 2)` is a square is a square or
twice a square. -/
lemma cm8R1_t_class {t z : ℚ} (ht : 0 < t) (h : z ^ 2 = t * (2 * t ^ 2 + 2)) :
    ∃ v : ℚ, t = v ^ 2 ∨ t = 2 * v ^ 2 := by
  obtain ⟨c, hc⟩ := cm8R1_clear_den (α := 2) (β := 2) (x := t) (z := z)
    (by push_cast; linear_combination h)
  obtain ⟨s, hs⟩ := cm8R1_int_class_of_coprime (fun p _ hp2 ↦ hp2) (fun p _ hp2 ↦ hp2)
    t.isCoprime_num_den hc
  have hsq : 0 ≤ ((s : ℚ) / t.den) ^ 2 := sq_nonneg _
  refine ⟨s / t.den, ?_⟩
  rcases hs with hs | hs | hs | hs
  · left
    have h3 := cm8R1_eq_of_num_mul_den (x := t) (k := 1) (s := s) (by rw [hs]; ring)
    refine h3.trans ?_
    push_cast
    ring
  · exfalso
    have h3 := cm8R1_eq_of_num_mul_den (x := t) (k := -1) (s := s) (by rw [hs]; ring)
    push_cast at h3
    linarith
  · right
    have h3 := cm8R1_eq_of_num_mul_den (x := t) (k := 2) (s := s) (by rw [hs])
    refine h3.trans ?_
    push_cast
    ring
  · exfalso
    have h3 := cm8R1_eq_of_num_mul_den (x := t) (k := -2) (s := s) (by rw [hs]; ring)
    push_cast at h3
    linarith

/-- The parameter `t` of a rational solution of `y² = x³ - x` whose `x`-coordinate is a nonzero
square `u²`: with `t = y / u + u²` one has `t² + 1 = 2 t x`, and `t` is a square or twice a
square. -/
lemma cm8R1_param {x y u : ℚ} (h : y ^ 2 = x ^ 3 - x) (hu : u ≠ 0) (hx : x = u ^ 2) :
    ∃ t v : ℚ, t ≠ 0 ∧ t ^ 2 + 1 = 2 * t * x ∧ (t = v ^ 2 ∨ t = 2 * v ^ 2) := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = y / u + u ^ 2 := ⟨_, rfl⟩
  have h2 : t ^ 2 + 1 = 2 * t * u ^ 2 := by
    rw [hx] at h
    rw [ht]
    field_simp
    linear_combination h
  have hu2 : 0 < u ^ 2 := by positivity
  have ht0 : 0 < t := by
    by_contra hneg
    have ht' : t ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr ht') hu2.le, sq_nonneg t]
  obtain ⟨v, hv⟩ := cm8R1_t_class ht0 (z := 2 * t * u) (by linear_combination (-2 * t) * h2)
  exact ⟨t, v, ht0.ne', by rw [hx]; exact h2, hv⟩

/-! ### The curve and its descent homomorphism -/

section cm8R1_descent

attribute [local instance] isElliptic_E1

/-- The curve `E1` has the form `y ^ 2 = cubic`. -/
theorem cm8R1_isCharNeTwoNF : (E1 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

attribute [local instance] cm8R1_isCharNeTwoNF

/-- The Weierstrass equation of `E1` in explicit form. -/
lemma cm8R1_equation_iff (x y : ℚ) : E1.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -1 * x + 0 ↔ y ^ 2 = x ^ 3 - x
  constructor <;> intro h <;> linear_combination h

/-- The cubic `f = X ^ 3 - X` of `E1`, evaluated at a rational number. -/
lemma cm8R1_eval_f (x : ℚ) : E1.f.eval x = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.eval_f]
  change x ^ 3 + 0 * x ^ 2 + -1 * x + 0 = x ^ 3 - x
  ring

/-- The rational roots of `f = X ^ 3 - X` are `0`, `1` and `-1`. -/
lemma cm8R1_eval_f_eq_zero_iff (x : ℚ) : E1.f.eval x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [cm8R1_eval_f]
  constructor
  · intro h
    have h' : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- `0` is a root of `f = X ^ 3 - X`. -/
lemma cm8R1_eval_f_zero : E1.f.eval 0 = 0 := (cm8R1_eval_f_eq_zero_iff 0).mpr (Or.inl rfl)

/-- The quadratic cofactor of the root `0` is `X ^ 2 - 1`. -/
lemma cm8R1_fCofactor_zero : E1.fCofactor 0 = Polynomial.X ^ 2 - 1 := by
  change Polynomial.X ^ 2 + Polynomial.C ((0 : ℚ) + 0) * Polynomial.X +
    Polynomial.C ((0 : ℚ) ^ 2 + 0 * 0 + -1) = Polynomial.X ^ 2 - 1
  simp only [add_zero, map_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add, map_neg, map_one]
  ring

/-- The quadratic cofactor of the root `1` is `X ^ 2 + X`. -/
lemma cm8R1_fCofactor_one : E1.fCofactor 1 = Polynomial.X ^ 2 + Polynomial.X := by
  change Polynomial.X ^ 2 + Polynomial.C ((1 : ℚ) + 0) * Polynomial.X +
    Polynomial.C ((1 : ℚ) ^ 2 + 0 * 1 + -1) = Polynomial.X ^ 2 + Polynomial.X
  simp only [add_zero, map_one, one_mul, one_pow, mul_one, add_neg_cancel, map_zero]

/-- The value at `0` of the quadratic cofactor of `x`. -/
lemma cm8R1_eval_fCofactor (x : ℚ) : (E1.fCofactor x).eval 0 = x ^ 2 - 1 := by
  change Polynomial.eval 0 (Polynomial.X ^ 2 + Polynomial.C (x + 0) * Polynomial.X +
    Polynomial.C (x ^ 2 + 0 * x + -1)) = x ^ 2 - 1
  simp only [add_zero, zero_mul, map_add, map_pow, map_neg, map_one, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Polynomial.eval_mul, Polynomial.eval_C, mul_zero, Polynomial.eval_neg,
    Polynomial.eval_one, zero_add]
  ring

/-- The decomposition `ℚ[X] / (X ^ 3 - X) ≃ ℚ × ℚ[X] / (X ^ 2 - 1)` given by the root `0`. -/
noncomputable def cm8R1_e : E1.A ≃* ℚ × E1.A' 0 :=
  (E1.equivProdA' cm8R1_eval_f_zero).toMulEquiv

/-- The first projection: evaluation at the root `0`. -/
noncomputable def cm8R1_phi1 : E1.A →* ℚ :=
  (MonoidHom.fst ℚ (E1.A' 0)).comp cm8R1_e.toMonoidHom

/-- The second projection: reduction modulo the cofactor `X ^ 2 - 1`. -/
noncomputable def cm8R1_phi2 : E1.A →* E1.A' 0 :=
  (MonoidHom.snd ℚ (E1.A' 0)).comp cm8R1_e.toMonoidHom

/-- The first projection maps the class of a polynomial to its value at `0`. -/
lemma cm8R1_phi1_mk (p : Polynomial ℚ) : cm8R1_phi1 (AdjoinRoot.mk E1.f p) = p.eval 0 := rfl

/-- The second projection maps the class of a polynomial to its class modulo `X ^ 2 - 1`. -/
lemma cm8R1_phi2_mk (p : Polynomial ℚ) :
    cm8R1_phi2 (AdjoinRoot.mk E1.f p) = AdjoinRoot.mk (E1.fCofactor 0) p := rfl

/-- The first component of the 2-descent homomorphism, with values in the nonzero rationals
modulo squares. -/
noncomputable def cm8R1_pi1 : Multiplicative E1.Point →* Units.modPow ℚ 2 :=
  (Units.modPow.map cm8R1_phi1 2).comp WeierstrassCurve.Affine.μ

/-- The second component of the 2-descent homomorphism, with values in the units of
`ℚ[X] / (X ^ 2 - 1)` modulo squares. -/
noncomputable def cm8R1_pi2 : Multiplicative E1.Point →* Units.modPow (E1.A' 0) 2 :=
  (Units.modPow.map cm8R1_phi2 2).comp WeierstrassCurve.Affine.μ

/-- A point at which the two components are trivial is in the kernel of `μ`. -/
lemma cm8R1_mu_eq_one (P : Multiplicative E1.Point) (h1 : cm8R1_pi1 P = 1)
    (h2 : cm8R1_pi2 P = 1) : WeierstrassCurve.Affine.μ P = 1 :=
  cm8R1_modPow_eq_one_of_prod cm8R1_e (WeierstrassCurve.Affine.μ P) h1 h2

/-- The first component at a point `(x, y)` with `f(x) ≠ 0` is the class of `x`. -/
lemma cm8R1_pi1_of_ne {x y : ℚ} (h : E1.Nonsingular x y) (hf : E1.f.eval x ≠ 0)
    (hx : IsUnit x) :
    cm8R1_pi1 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) = hx.unit := by
  rw [cm8R1_pi1, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  refine cm8R1_unit_congr ?_ _ _
  rw [cm8R1_phi1_mk, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero]

/-- The first component at a point `(x, y)` with `f(x) = 0` is the class of `x ^ 2 + x - 1`,
the value at `0` of `x - X + (the quadratic cofactor of x)`. -/
lemma cm8R1_pi1_of_eq {x y : ℚ} (h : E1.Nonsingular x y) (hf : E1.f.eval x = 0)
    (hx : IsUnit (x ^ 2 + x - 1)) :
    cm8R1_pi1 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) = hx.unit := by
  rw [cm8R1_pi1, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  refine cm8R1_unit_congr ?_ _ _
  rw [cm8R1_phi1_mk, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, cm8R1_eval_fCofactor]
  ring

/-- A point `(x, y)` with `f(x) = 0` and `x ^ 2 + x - 1 < 0` is not in the kernel of the first
component: a negative rational number is not a square. -/
lemma cm8R1_pi1_ne_one {x y : ℚ} (h : E1.Nonsingular x y) (hf : E1.f.eval x = 0)
    (hx : x ^ 2 + x - 1 < 0) :
    cm8R1_pi1 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) ≠ 1 := by
  intro hP
  rw [cm8R1_pi1_of_eq h hf (isUnit_iff_ne_zero.mpr hx.ne), Units.modPow.unit_eq_one_iff] at hP
  obtain ⟨z, hz⟩ := hP
  nlinarith [sq_nonneg z]

/-- The second component at a point `(x, y)` with `f(x) ≠ 0` is the class of `x - θ`, where `θ`
is the class of `X`. -/
lemma cm8R1_pi2_of_ne {x y : ℚ} (h : E1.Nonsingular x y) (hf : E1.f.eval x ≠ 0)
    (hx : IsUnit (AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C x - Polynomial.X))) :
    cm8R1_pi2 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) = hx.unit := by
  rw [cm8R1_pi2, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  exact cm8R1_unit_congr (cm8R1_phi2_mk _) _ _

/-- The second component at a point `(x, y)` with `f(x) = 0` is the class of
`x - θ + (the quadratic cofactor of x at θ)`. -/
lemma cm8R1_pi2_of_eq {x y : ℚ} (h : E1.Nonsingular x y) (hf : E1.f.eval x = 0)
    (hx : IsUnit (AdjoinRoot.mk (E1.fCofactor 0)
      (Polynomial.C x - Polynomial.X + E1.fCofactor x))) :
    cm8R1_pi2 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) = hx.unit := by
  rw [cm8R1_pi2, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  exact cm8R1_unit_congr (cm8R1_phi2_mk _) _ _

/-- A nonzero rational number is a unit of `ℚ[X] / (X ^ 2 - 1)`. -/
lemma cm8R1_isUnit_mk_C {q : ℚ} (hq : q ≠ 0) :
    IsUnit (AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C q)) :=
  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq)).map (AdjoinRoot.mk (E1.fCofactor 0))

/-- The class of `2` in the units of `ℚ[X] / (X ^ 2 - 1)` modulo squares. -/
noncomputable def cm8R1_c2 : Units.modPow (E1.A' 0) 2 :=
  ((cm8R1_isUnit_mk_C two_ne_zero).unit : (E1.A' 0)ˣ)

/-- The key identity: if `t ^ 2 + 1 = 2 * t * x`, then `2 * t * (x - θ) = (t - θ) ^ 2` in
`ℚ[X] / (X ^ 2 - 1)`, where `θ` is the class of `X`. -/
lemma cm8R1_key_identity {x t : ℚ} (h : t ^ 2 + 1 = 2 * t * x) :
    AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C (2 * t)) *
        AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C x - Polynomial.X) =
      AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C t - Polynomial.X) ^ 2 := by
  rw [← map_mul, ← map_pow, AdjoinRoot.mk_eq_mk]
  refine ⟨-1, ?_⟩
  have hC := congrArg (Polynomial.C : ℚ → Polynomial ℚ) h
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.C_ofNat] at hC
  rw [cm8R1_fCofactor_zero, map_mul, Polynomial.C_ofNat]
  linear_combination (-1 : Polynomial ℚ) * hC

/-- At the point `(1, 0)` the polynomial `1 - X + (X ^ 2 + X)` is congruent to `2` modulo
`X ^ 2 - 1`. -/
lemma cm8R1_mk_one :
    AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C 1 - Polynomial.X + E1.fCofactor 1) =
      AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C 2) := by
  rw [AdjoinRoot.mk_eq_mk]
  refine ⟨1, ?_⟩
  rw [cm8R1_fCofactor_one, cm8R1_fCofactor_zero, map_one, Polynomial.C_ofNat]
  ring

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm8R1_nonsingular_T : E1.Nonsingular 0 0 :=
  WeierstrassCurve.Affine.nonsingular_of_eval_f_eq_zero cm8R1_eval_f_zero

/-- The point `(1, 0)` of order two is nonsingular. -/
lemma cm8R1_nonsingular_T1 : E1.Nonsingular 1 0 :=
  WeierstrassCurve.Affine.nonsingular_of_eval_f_eq_zero
    ((cm8R1_eval_f_eq_zero_iff 1).mpr (Or.inr (Or.inl rfl)))

/-- The point `(-1, 0)` of order two is nonsingular. -/
lemma cm8R1_nonsingular_T2 : E1.Nonsingular (-1) 0 :=
  WeierstrassCurve.Affine.nonsingular_of_eval_f_eq_zero
    ((cm8R1_eval_f_eq_zero_iff (-1)).mpr (Or.inr (Or.inr rfl)))

/-- The point `T = (0, 0)` of order two. -/
abbrev cm8R1_T : E1.Point := WeierstrassCurve.Affine.Point.some 0 0 cm8R1_nonsingular_T

/-- The point `(1, 0)` of order two. -/
abbrev cm8R1_T1 : E1.Point := WeierstrassCurve.Affine.Point.some 1 0 cm8R1_nonsingular_T1

/-- The point `(-1, 0)` of order two. -/
abbrev cm8R1_T2 : E1.Point := WeierstrassCurve.Affine.Point.some (-1) 0 cm8R1_nonsingular_T2

/-- The first component takes at most two values: `1` and its value at `T = (0, 0)`. -/
lemma cm8R1_pi1_mem (P : E1.Point) :
    cm8R1_pi1 (Multiplicative.ofAdd P) = 1 ∨
      cm8R1_pi1 (Multiplicative.ofAdd P) = cm8R1_pi1 (Multiplicative.ofAdd cm8R1_T) := by
  have hm1 : IsUnit ((0 : ℚ) ^ 2 + 0 - 1) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [cm8R1_pi1_of_eq cm8R1_nonsingular_T cm8R1_eval_f_zero hm1]
  rcases P with _ | ⟨x, y, h⟩
  · left
    exact map_one cm8R1_pi1
  · by_cases hf : E1.f.eval x = 0
    · rcases (cm8R1_eval_f_eq_zero_iff x).mp hf with rfl | rfl | rfl
      · right
        exact cm8R1_pi1_of_eq h hf hm1
      · left
        have h1 : IsUnit ((1 : ℚ) ^ 2 + 1 - 1) := isUnit_iff_ne_zero.mpr (by norm_num)
        rw [cm8R1_pi1_of_eq h hf h1, Units.modPow.unit_eq_one_iff]
        exact ⟨1, by norm_num⟩
      · right
        have h1 : IsUnit ((-1 : ℚ) ^ 2 + -1 - 1) := isUnit_iff_ne_zero.mpr (by norm_num)
        rw [cm8R1_pi1_of_eq h hf h1]
        exact cm8R1_unit_congr (by norm_num) _ _
    · have hx0 : x ≠ 0 := fun h0 ↦ hf ((cm8R1_eval_f_eq_zero_iff x).mpr (Or.inl h0))
      have hx : IsUnit x := isUnit_iff_ne_zero.mpr hx0
      rw [cm8R1_pi1_of_ne h hf hx]
      obtain ⟨u, hu | hu⟩ := cm8R1_x_class ((cm8R1_equation_iff x y).mp h.1)
      · left
        rw [Units.modPow.unit_eq_one_iff]
        exact ⟨u, hu.symm⟩
      · right
        exact cm8R1_unit_eq_unit _ _ u (by rw [hu]; ring)

/-- On the kernel of the first component, the second component takes at most two values: `1`
and the class of `2`. -/
lemma cm8R1_pi2_mem (P : E1.Point) (hP : cm8R1_pi1 (Multiplicative.ofAdd P) = 1) :
    cm8R1_pi2 (Multiplicative.ofAdd P) = 1 ∨ cm8R1_pi2 (Multiplicative.ofAdd P) = cm8R1_c2 := by
  rcases P with _ | ⟨x, y, h⟩
  · left
    exact map_one cm8R1_pi2
  · by_cases hf : E1.f.eval x = 0
    · rcases (cm8R1_eval_f_eq_zero_iff x).mp hf with rfl | rfl | rfl
      · exact absurd hP (cm8R1_pi1_ne_one h hf (by norm_num))
      · right
        have h1 : IsUnit (AdjoinRoot.mk (E1.fCofactor 0)
            (Polynomial.C 1 - Polynomial.X + E1.fCofactor 1)) :=
          cm8R1_mk_one ▸ cm8R1_isUnit_mk_C two_ne_zero
        rw [cm8R1_pi2_of_eq h hf h1]
        exact cm8R1_unit_congr cm8R1_mk_one _ _
      · exact absurd hP (cm8R1_pi1_ne_one h hf (by norm_num))
    · have hx0 : x ≠ 0 := fun h0 ↦ hf ((cm8R1_eval_f_eq_zero_iff x).mpr (Or.inl h0))
      have hx : IsUnit x := isUnit_iff_ne_zero.mpr hx0
      rw [cm8R1_pi1_of_ne h hf hx, Units.modPow.unit_eq_one_iff] at hP
      obtain ⟨u, hu⟩ := hP
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact hx0 (by rw [← hu]; ring)
      obtain ⟨t, v, ht0, hrel, hv⟩ :=
        cm8R1_param ((cm8R1_equation_iff x y).mp h.1) hu0 hu.symm
      have hb : IsUnit (AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C x - Polynomial.X)) :=
        ((E1.isUnit_mk_iff cm8R1_eval_f_zero).mp
          (WeierstrassCurve.Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hf)).2
      have h2t : (2 * t : ℚ) ≠ 0 := mul_ne_zero two_ne_zero ht0
      -- the value is the class of the rational number `2 * t`
      rw [cm8R1_pi2_of_ne h hf hb,
        ← cm8R1_unit_eq_unit (cm8R1_isUnit_mk_C h2t) hb _ (cm8R1_key_identity hrel)]
      rcases hv with hv | hv
      · -- `t = v ^ 2`: the class of `2 * t` is the class of `2`
        right
        refine cm8R1_unit_eq_unit _ _ (AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C (2 * v))) ?_
        rw [← map_mul, ← map_pow, ← Polynomial.C_mul, ← Polynomial.C_pow, hv]
        congr 2
        ring
      · -- `t = 2 * v ^ 2`: `2 * t` is the square of `2 * v`
        left
        rw [Units.modPow.unit_eq_one_iff]
        refine ⟨AdjoinRoot.mk (E1.fCofactor 0) (Polynomial.C (2 * v)), ?_⟩
        rw [← map_pow, ← Polynomial.C_pow, hv]
        congr 2
        ring

/-! ### The index of the subgroup of doubles -/

/-- The descent homomorphism with its two components. -/
noncomputable def cm8R1_Phi :
    Multiplicative E1.Point →* Units.modPow ℚ 2 × Units.modPow (E1.A' 0) 2 :=
  cm8R1_pi1.prod cm8R1_pi2

/-- The descent homomorphism takes at most four values. -/
lemma cm8R1_Phi_mem (P : E1.Point) :
    cm8R1_Phi (Multiplicative.ofAdd P) = 1 ∨
      cm8R1_Phi (Multiplicative.ofAdd P) = (1, cm8R1_c2) ∨
      cm8R1_Phi (Multiplicative.ofAdd P) = cm8R1_Phi (Multiplicative.ofAdd cm8R1_T) ∨
      cm8R1_Phi (Multiplicative.ofAdd P) =
        cm8R1_Phi (Multiplicative.ofAdd cm8R1_T) * (1, cm8R1_c2) := by
  have hT : cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T) *
      cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T) = 1 := by
    rw [← sq, Units.modPow.pow_eq_one]
  rcases cm8R1_pi1_mem P with h1 | h1
  · rcases cm8R1_pi2_mem P h1 with h2 | h2
    · left
      exact Prod.ext h1 h2
    · right; left
      exact Prod.ext h1 h2
  · have h1' : cm8R1_pi1 (Multiplicative.ofAdd (P + cm8R1_T)) = 1 := by
      rw [ofAdd_add, map_mul, h1, ← sq, Units.modPow.pow_eq_one]
    have h2' := cm8R1_pi2_mem _ h1'
    rw [ofAdd_add, map_mul] at h2'
    rcases h2' with h2 | h2
    · right; right; left
      exact Prod.ext h1 (mul_right_cancel (h2.trans hT.symm))
    · right; right; right
      refine Prod.ext (h1.trans (mul_one _).symm) ?_
      calc cm8R1_pi2 (Multiplicative.ofAdd P)
          = cm8R1_pi2 (Multiplicative.ofAdd P) * (cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T) *
              cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T)) := by rw [hT, mul_one]
        _ = cm8R1_c2 * cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T) := by rw [← mul_assoc, h2]
        _ = cm8R1_pi2 (Multiplicative.ofAdd cm8R1_T) * cm8R1_c2 := mul_comm _ _

/-- The subgroup of doubles has index at most `4` in the group of rational points of `E1`. -/
lemma cm8R1_index_le : (nsmulAddMonoidHom (α := E1.Point) 2).range.index ≤ 4 := by
  have hker : cm8R1_Phi.ker ≤ (WeierstrassCurve.Affine.μ (W := E1)).ker := by
    intro P hP
    rw [MonoidHom.mem_ker] at hP ⊢
    have hP' : (cm8R1_pi1 P, cm8R1_pi2 P) = (1, 1) := hP
    exact cm8R1_mu_eq_one P (congrArg Prod.fst hP') (congrArg Prod.snd hP')
  obtain ⟨hpos, hle⟩ := cm8R1_index_ker_le_four cm8R1_Phi 1 (1, cm8R1_c2)
    (cm8R1_Phi (Multiplicative.ofAdd cm8R1_T))
    (cm8R1_Phi (Multiplicative.ofAdd cm8R1_T) * (1, cm8R1_c2)) fun P' ↦ by
      obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
      exact cm8R1_Phi_mem P
  rw [← AddSubgroup.index_toSubgroup, ← WeierstrassCurve.Affine.ker_μ_eq]
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hker)).trans hle

/-! ### The points killed by `2` -/

/-- A rational point of `E1` is killed by `2` iff it is `0`, `(0, 0)`, `(1, 0)` or `(-1, 0)`. -/
lemma cm8R1_two_nsmul_eq_zero_iff (P : E1.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = cm8R1_T ∨ P = cm8R1_T1 ∨ P = cm8R1_T2 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
  · rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rintro ⟨-, hy⟩
      have hy0 : y = 0 := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF] at hy
        linarith
      subst hy0
      have hfx : E1.f.eval x = 0 := by
        have he := (cm8R1_equation_iff x 0).mp h.1
        rw [cm8R1_eval_f]
        linear_combination -he
      rcases (cm8R1_eval_f_eq_zero_iff x).mp hfx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h0 | h0 | h0 | h0)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
      all_goals
        rw [WeierstrassCurve.Affine.Point.some.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact ⟨rfl, by rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num⟩

/-- There are exactly four rational points of `E1` killed by `2`. -/
lemma cm8R1_card_ker : Nat.card (nsmulAddMonoidHom (α := E1.Point) 2).ker = 4 := by
  have hset : ((nsmulAddMonoidHom (α := E1.Point) 2).ker : Set E1.Point) =
      {0, cm8R1_T, cm8R1_T1, cm8R1_T2} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      cm8R1_two_nsmul_eq_zero_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := E1.Point) 2).ker =
      ((nsmulAddMonoidHom (α := E1.Point) 2).ker : Set E1.Point).ncard := rfl
  have h23 : cm8R1_T1 ≠ cm8R1_T2 := by
    rw [Ne, WeierstrassCurve.Affine.Point.some.injEq]
    norm_num
  have h1 : cm8R1_T ∉ ({cm8R1_T1, cm8R1_T2} : Set E1.Point) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num
  have h0 : (0 : E1.Point) ∉ ({cm8R1_T, cm8R1_T1, cm8R1_T2} : Set E1.Point) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h) <;> exact WeierstrassCurve.Affine.Point.some_ne_zero _ h.symm
  rw [h, hset, Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, Set.ncard_pair h23]

end cm8R1_descent

/-- The group of rational points of `E1` has rank zero: by the Mordell-Weil theorem the index of
the subgroup of doubles, which is at most `4`, is `2 ^ rank` times the number `4` of points
killed by `2`. -/
theorem finrank_point_E1 : Module.finrank ℤ E1.Point = 0 := by
  have hE : E1.IsElliptic := isElliptic_E1
  have hfg : IsAddFG E1.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have h := AddSubgroup.index_range_nsmul_of_fg E1.Point (n := 2) two_ne_zero
  rw [cm8R1_card_ker] at h
  have h4 := cm8R1_index_le
  have h1 : 2 ^ Module.finrank ℤ E1.Point ≤ 2 ^ 0 := by omega
  exact Nat.le_zero.mp ((Nat.pow_le_pow_iff_right (by norm_num)).mp h1)

end OMACM8

end cm8R1_piece

section cm8Rn1_piece

namespace OMACM8

/-! Package cm8Rn1: the group of rational points of the curve `En1 : y² = x³ + x` has rank zero.

The two results of this file are

* `OMACM8.isElliptic_En1`: the curve is elliptic, its discriminant being `-64`;
* `OMACM8.finrank_point_En1`: its group of rational points has rank zero.

The proof of the second statement is elementary: the only rational solution of `y² = x³ + x` is
`(0, 0)`, so the group of rational points has two elements, and a finite abelian group has rank
zero.

Let `(x, y)` be a rational solution with `y ≠ 0`. If `x² = 1`, then `y² = 2 x` is `2` or `-2`,
which are not squares of rational numbers. Otherwise `u = (1 - x²) / (2 y)` and
`v = (x⁴ + 6 x² + 1) / (4 (x³ + x))` satisfy `v² = u⁴ + 1` with `u ≠ 0` (this is the image of
`(x, y)` under the 2-isogeny to `Y² = X³ - 4 X`, namely `X = y² / x²`, `Y = y (1 - x²) / x²`,
followed by `u = Y / (2 X)`, `v = X / 4 + 1 / X`), and clearing denominators gives integers `a`,
`b`, `c` with `a`, `b` nonzero and `a⁴ + b⁴ = c²`, which Fermat showed to be impossible
(`not_fermat_42`). Hence `y = 0`, and then `x (x² + 1) = 0` gives `x = 0`. -/


/-- The discriminant of `En1` is `-64`. -/
lemma cm8Rn1_discr_En1 : En1.Δ = -64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `En1` is elliptic: its discriminant `-64` is a unit of the rationals. -/
theorem isElliptic_En1 : En1.IsElliptic :=
  ⟨by rw [cm8Rn1_discr_En1]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- A rational number whose square is an integer is an integer. -/
lemma cm8Rn1_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- The quartic `v² = u⁴ + 1` has no rational point with `u` nonzero (Fermat, exponent four). -/
lemma cm8Rn1_quartic {u v : ℚ} (hu : u ≠ 0) : v ^ 2 ≠ u ^ 4 + 1 := by
  intro h
  have key : (v * (u.den : ℚ) ^ 2) ^ 2 = ((u.num ^ 4 + (u.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num u, mul_pow, h]
    ring
  obtain ⟨c, hc⟩ := cm8Rn1_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  exact not_fermat_42 (Rat.num_ne_zero.mpr hu) (Int.natCast_ne_zero.mpr u.den_ne_zero)
    (by exact_mod_cast key.symm)

/-- A rational solution of `y² = x³ + x` has `y = 0`. -/
lemma cm8Rn1_y_eq_zero {x y : ℚ} (h : y ^ 2 = x ^ 3 + x) : y = 0 := by
  by_contra hy
  have hs : x ^ 3 + x ≠ 0 := by
    rw [← h]
    exact pow_ne_zero 2 hy
  by_cases hx : x ^ 2 = 1
  · -- `x = 1` or `x = -1`, and `y² = 2` or `y² = -2`
    have hx' : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hx' with h1 | h1
    · have hx1 : x = 1 := sub_eq_zero.mp h1
      rw [hx1] at h
      have h2 : IsSquare (2 : ℚ) := ⟨y, by rw [← sq, h]; norm_num⟩
      exact absurd h2 (by norm_num)
    · have hx1 : x = -1 := eq_neg_of_add_eq_zero_left h1
      rw [hx1] at h
      nlinarith [sq_nonneg y]
  · -- the point `u = (1 - x²) / (2 y)`, `v = (x⁴ + 6 x² + 1) / (4 (x³ + x))` of `v² = u⁴ + 1`
    have hu : (1 - x ^ 2) / (2 * y) ≠ 0 :=
      div_ne_zero (fun h0 ↦ hx (by linear_combination -h0)) (mul_ne_zero two_ne_zero hy)
    refine cm8Rn1_quartic (u := (1 - x ^ 2) / (2 * y))
      (v := (x ^ 4 + 6 * x ^ 2 + 1) / (4 * (x ^ 3 + x))) hu ?_
    have hu2 : ((1 - x ^ 2) / (2 * y)) ^ 2 = (1 - x ^ 2) ^ 2 / (4 * (x ^ 3 + x)) := by
      rw [div_pow, mul_pow, h]
      norm_num
    have hu4 : ((1 - x ^ 2) / (2 * y)) ^ 4 = ((1 - x ^ 2) ^ 2 / (4 * (x ^ 3 + x))) ^ 2 := by
      rw [← hu2]
      ring
    have hd : (4 * (x ^ 3 + x)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero four_ne_zero hs)
    rw [hu4, div_pow, div_pow, div_add_one hd]
    congr 1
    ring

/-- The only rational solution of `y² = x³ + x` is `(0, 0)`. -/
lemma cm8Rn1_eq_zero_of_sq_eq {x y : ℚ} (h : y ^ 2 = x ^ 3 + x) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := cm8Rn1_y_eq_zero h
  subst hy
  have h3 : x * (x ^ 2 + 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact ⟨h0, rfl⟩
  · nlinarith [sq_nonneg x]

/-- The Weierstrass equation of `En1` in explicit form. -/
lemma cm8Rn1_equation_iff (x y : ℚ) : En1.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 1 * x + 0 ↔ y ^ 2 = x ^ 3 + x
  constructor <;> intro h <;> linear_combination h

/-- The only affine rational point of `En1` is `(0, 0)`. -/
lemma cm8Rn1_affine_points {x y : ℚ} (h : En1.Equation x y) : x = 0 ∧ y = 0 :=
  cm8Rn1_eq_zero_of_sq_eq ((cm8Rn1_equation_iff x y).mp h)

/-- A Weierstrass curve whose affine nonsingular points all lie in a finite set has finitely many
nonsingular points. -/
lemma cm8Rn1_finite_point_of_finite {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
    {s : Set (R × R)} (hs : s.Finite) (h : ∀ x y : R, W.Nonsingular x y → (x, y) ∈ s) :
    Finite W.Point := by
  have hsub : {xy : R × R | W.Nonsingular xy.1 xy.2} ⊆ s := fun xy hxy ↦ h xy.1 xy.2 hxy
  have : Finite {xy : R × R // W.Nonsingular xy.1 xy.2} := (hs.subset hsub).to_subtype
  exact Finite.of_equiv (Option {xy : R × R // W.Nonsingular xy.1 xy.2})
    W.nonsingularPointEquiv.symm

/-- The group of rational points of `En1` is finite (it consists of `0` and `(0, 0)`). -/
theorem cm8Rn1_finite_point_En1 : Finite En1.Point :=
  cm8Rn1_finite_point_of_finite En1 (Set.finite_singleton ((0 : ℚ), (0 : ℚ))) fun x y h ↦ by
    obtain ⟨rfl, rfl⟩ := cm8Rn1_affine_points h.1
    exact Set.mem_singleton _

/-- A finite abelian group has rank zero over the integers. -/
lemma cm8Rn1_finrank_int_of_finite (M : Type*) [AddCommGroup M] [Finite M] :
    Module.finrank ℤ M = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero <| rank_eq_zero_iff.mpr fun x =>
    ⟨(Nat.card M : ℤ), Int.natCast_ne_zero.mpr Nat.card_pos.ne', by
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'⟩

/-- The group of rational points of `En1` has rank zero. -/
theorem finrank_point_En1 : Module.finrank ℤ En1.Point = 0 := by
  have := cm8Rn1_finite_point_En1
  exact cm8Rn1_finrank_int_of_finite En1.Point

end OMACM8

end cm8Rn1_piece

section cm8Rn2_piece

namespace OMACM8

-- The elliptic curve `y² = x³ + 2x` over the rationals (the curve `y² = x³ - D x` with `D = -2`).

/-! Package `cm8Rn2`: the group of rational points of the curve `En2 : y² = x³ + 2x` has rank 0.

The two results of this file are

* `OMACM8.isElliptic_En2`: the curve is elliptic, its discriminant being `-512`;
* `OMACM8.finrank_point_En2`: its group `Γ` of rational points has rank zero.

The proof of the second statement is a complete 2-descent. Let `T = (0, 0)`.

* The points killed by `2` are `0` and `T`, because `x ^ 2 + 2` has no rational root
  (`cm8Rn2_card_ker`).
* Composing the 2-descent homomorphism `μ` of the library with the evaluation at the rational root
  `0` of `X ^ 3 + 2 X` gives a homomorphism `cm8Rn2_alpha En2 rfl` from `Γ` to the nonzero
  rationals modulo squares. It maps `(x, y)` with `x ≠ 0` to the class of `x`, and `T` to the
  class of `2` (`cm8Rn2_alpha_some_of_ne`, `cm8Rn2_alpha_some_zero`).
* Its image is contained in `{1, 2}` (`cm8Rn2_alpha_mem`): if `x ≠ 0` then `x > 0`, and `x` is a
  square or twice a square (`cm8Rn2_x_class`, by the descent step `cm8Rn2_rat_sq_class`: write
  `x = a / b` in lowest terms, then `a * b * (a ^ 2 + 2 * b ^ 2)` is an integer square and the only
  prime that can divide both `a * b` and `a ^ 2 + 2 * b ^ 2` is `2`).
* Its kernel is `2 Γ` (`cm8Rn2_exists_two_smul_of_alpha_eq_one`). Indeed let `(x, y)` be a point
  with `x = u ^ 2`, `u ≠ 0`. Put `w = y / u`, so that `w ^ 2 = u ^ 4 + 2`, and `t = w + u ^ 2`, so
  that `2 * t * u ^ 2 = t ^ 2 - 2`. Then `t * (2 * t ^ 2 - 4)` is the square of `2 * t * u`, and the
  descent step gives `t = ± s ^ 2` or `t = ± 2 * s ^ 2` (`cm8Rn2_param_class`). The cases
  `t = s ^ 2` and `t = -2 * s ^ 2` are impossible: they give a rational point on the quartic
  `v ^ 2 = 2 * r ^ 4 - 4` (with `r = s`, respectively `r = 1 / s`), and in lowest terms `r = a / b`
  this is an integer solution of `c ^ 2 = 2 * a ^ 4 - 4 * b ^ 4`, which is impossible modulo `16`
  unless `a` and `b` are both even (`cm8Rn2_quartic`). In the cases `t = 2 * s ^ 2` and
  `t = -s ^ 2` there is a rational `r` (`r = s`, respectively `r = 1 / s`) with
  `4 * r ^ 4 - 4 * r ^ 2 * u ^ 2 = 2`, and then `ξ = 2 * r ^ 2 + 2 * r * u`, `l = 2 * r + u`,
  `m = -(ξ * u)` satisfy the polynomial identity of
  `WeierstrassCurve.Affine.exists_eq_two_smul_iff`, so that the point is a double
  (`cm8Rn2_two_smul_of_param`, `cm8Rn2_two_smul_of_param_t`, `cm8Rn2_exists_two_smul`).
* Hence `2 Γ` has index at most `2` (`cm8Rn2_index_le_of_alpha`, `cm8Rn2_index_le`), and the
  Mordell-Weil theorem gives `2 ^ rank * 2 ≤ 2` (`AddSubgroup.index_range_nsmul_of_fg`), hence the
  rank is `0` (`cm8Rn2_finrank_eq_zero_of_index_le`).

The lemmas of the first five sections do not depend on the curve `En2`: they hold for all curves
`y² = x³ + b x` (or more generally), and can be reused for the other curves of this family.
-/

/-- The discriminant of `En2` is `-512 = -2 ^ 9`. -/
lemma cm8Rn2_discr_En2 : En2.Δ = -512 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `En2` is elliptic: its discriminant `-512` is a unit of the rationals. -/
theorem isElliptic_En2 : En2.IsElliptic :=
  ⟨by rw [cm8Rn2_discr_En2]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- The curve `En2` has the form `y ^ 2 = cubic`. -/
theorem cm8Rn2_isCharNeTwoNF_En2 : (En2 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-! ### 1. Elementary arithmetic: classes of rational numbers modulo squares and `±2`
(independent of the curve) -/

/-- A rational number whose square is an integer is an integer. -/
lemma cm8Rn2_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then `m` is, up to sign, a square or twice a square. -/
lemma cm8Rn2_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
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
lemma cm8Rn2_int_class_of_coprime {α β a b c : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) (hab : IsCoprime a b)
    (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ s : ℤ, a * b = s ^ 2 ∨ a * b = -s ^ 2 ∨ a * b = 2 * s ^ 2 ∨ a * b = -(2 * s ^ 2) := by
  refine cm8Rn2_int_sq_class h fun p hp hpm hpn ↦ ?_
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
lemma cm8Rn2_rat_sq_class {α β : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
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
  obtain ⟨c, hc⟩ := cm8Rn2_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
    exact_mod_cast key.symm
  obtain ⟨s, hs⟩ := cm8Rn2_int_class_of_coprime hα hβ x.isCoprime_num_den keyZ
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

/-- The parameter of a rational point `(u², y)` of a curve `y² = x³ + b x`, where `u ≠ 0` and the
integer `b ≠ 0` has no odd prime factor: with `w = y / u`, so that `w² = u⁴ + b`, the number
`t = w + u²` satisfies `2 t u² = t² - b`, hence `t (2 t² - 2 b)` is the square of `2 t u` and `t`
is, up to sign, a square or twice a square. -/
lemma cm8Rn2_param_class {b : ℤ} (hb0 : b ≠ 0) (hb : ∀ p : ℤ, Prime p → p ∣ b → p ∣ 2)
    {u y : ℚ} (hu : u ≠ 0) (he : y ^ 2 = (u ^ 2) ^ 3 + b * u ^ 2) :
    ∃ t s : ℚ, t ≠ 0 ∧ s ≠ 0 ∧ 2 * t * u ^ 2 = t ^ 2 - b ∧
      (t = s ^ 2 ∨ t = -s ^ 2 ∨ t = 2 * s ^ 2 ∨ t = -(2 * s ^ 2)) := by
  -- `w = y / u` satisfies `w² = u⁴ + b`
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w * u = y := ⟨y / u, div_mul_cancel₀ y hu⟩
  have hw2 : w ^ 2 = u ^ 4 + b := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hu) ?_
    rw [← hw] at he
    linear_combination he
  -- `t = w + u²` satisfies `2 t u² = t² - b`
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = w + u ^ 2 := ⟨_, rfl⟩
  have h2 : 2 * t * u ^ 2 = t ^ 2 - b := by
    rw [ht]
    linear_combination -hw2
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hbq : (b : ℚ) = 0 := by linear_combination h2
    exact hb0 (by exact_mod_cast hbq)
  have h2b : ∀ p : ℤ, Prime p → p ∣ -2 * b → p ∣ 2 := by
    intro p hp hpb
    rcases hp.dvd_or_dvd hpb with hp2 | hpb'
    · exact dvd_neg.mp hp2
    · exact hb p hp hpb'
  obtain ⟨s, hs0, hs⟩ := cm8Rn2_rat_sq_class (α := 2) (β := -2 * b) (x := t) (z := 2 * t * u)
    (fun p _ hp2 ↦ hp2) h2b ht0 (by push_cast; linear_combination (2 * t) * h2)
  exact ⟨t, s, ht0, hs0, h2, hs⟩

/-! ### 2. The halving criterion (for all curves `y² = x³ + b x` over a field) -/

/-- Halving criterion for a curve `y² = x³ + b x` over a field: a point with `x = u²` is twice a
point as soon as `4 s⁴ - 4 s² u² = b` for some `s`. (With `w = y / u` and `t = w + u²` one has
`2 t u² = t² - b`, so that `s` exists as soon as `t` is twice a square.) -/
lemma cm8Rn2_two_smul_of_param {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsCharNeTwoNF] [W.IsElliptic]
    (ha₂ : W.a₂ = 0) (ha₆ : W.a₆ = 0) {x y : K} (h : W.Nonsingular x y) {u s : K}
    (hx : x = u ^ 2) (hs : 4 * s ^ 4 - 4 * s ^ 2 * u ^ 2 = W.a₄) :
    ∃ P : W.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  rw [WeierstrassCurve.Affine.exists_eq_two_smul_iff]
  -- `ξ = 2 s² + 2 s u`, `l = 2 s + u`, `m = -(ξ u)`
  refine ⟨2 * s ^ 2 + 2 * s * u, 2 * s + u, -((2 * s ^ 2 + 2 * s * u) * u), ?_⟩
  -- the three coefficient identities
  have c2 : (2 * s + u) ^ 2 - 2 * (2 * s ^ 2 + 2 * s * u) - x = 0 := by
    rw [hx]; ring
  have c1 : (2 * s ^ 2 + 2 * s * u) ^ 2 + 2 * (2 * s ^ 2 + 2 * s * u) * x - W.a₄ +
      2 * (2 * s + u) * (-((2 * s ^ 2 + 2 * s * u) * u)) = 0 := by
    rw [hx]; linear_combination hs
  have c0 : (-((2 * s ^ 2 + 2 * s * u) * u)) ^ 2 - (2 * s ^ 2 + 2 * s * u) ^ 2 * x = 0 := by
    rw [hx]; ring
  have hf : W.f = Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C W.a₄ * Polynomial.X + Polynomial.C 0 := by
    rw [WeierstrassCurve.Affine.f, ha₂, ha₆]
  -- the difference of the two sides of the polynomial identity, for arbitrary `ξ`, `l`, `m`
  have key : ∀ ξ l m : K,
      (Polynomial.X - Polynomial.C ξ) ^ 2 * (Polynomial.X - Polynomial.C x) -
        (W.f - (Polynomial.C l * Polynomial.X + Polynomial.C m) ^ 2) =
      Polynomial.C (l ^ 2 - 2 * ξ - x) * Polynomial.X ^ 2 +
        Polynomial.C (ξ ^ 2 + 2 * ξ * x - W.a₄ + 2 * l * m) * Polynomial.X +
        Polynomial.C (m ^ 2 - ξ ^ 2 * x) := by
    intro ξ l m
    rw [hf]
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat]
    ring
  rw [← sub_eq_zero, key, c2, c1, c0]
  simp only [map_zero, zero_mul, add_zero]

/-- Halving criterion for a curve `y² = x³ + b x` over a field, in terms of the parameter `t` of a
point with `x = u²` (a nonzero solution of `2 t u² = t² - b`, see `cm8Rn2_param_class`): the point
is twice a point as soon as `t` is twice a square or `-b / t` is twice a square. (The second case
is the first one for the opposite point, whose parameter is `-b / t`.) -/
lemma cm8Rn2_two_smul_of_param_t {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsCharNeTwoNF] [W.IsElliptic]
    (ha₂ : W.a₂ = 0) (ha₆ : W.a₆ = 0) {x y : K} (h : W.Nonsingular x y) {u t s : K}
    (hx : x = u ^ 2) (ht : 2 * t * u ^ 2 = t ^ 2 - W.a₄) (ht0 : t ≠ 0)
    (hs : t = 2 * s ^ 2 ∨ 2 * s ^ 2 * t = -W.a₄) :
    ∃ P : W.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  refine cm8Rn2_two_smul_of_param ha₂ ha₆ h (s := s) hx ?_
  rcases hs with hs | hs
  · rw [hs] at ht
    linear_combination -ht
  · refine mul_left_cancel₀ (pow_ne_zero 2 ht0) ?_
    linear_combination (2 * s ^ 2 * t - t ^ 2) * hs + (-2 * s ^ 2 * t) * ht

/-! ### 3. Classes modulo squares (independent of the curve) -/

/-- The class of a nonzero element of a field in the group of nonzero elements modulo squares. -/
def cm8Rn2_cls {K : Type*} [Field K] (q : K) (hq : q ≠ 0) : Units.modPow K 2 :=
  QuotientGroup.mk (Units.mk0 q hq)

/-- The class of a nonzero element is trivial iff the element is a square. -/
lemma cm8Rn2_cls_eq_one_iff {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    cm8Rn2_cls q hq = 1 ↔ IsSquare q :=
  Units.modPow.mk_eq_one_iff_isSquare

/-- The class of a product is the product of the classes. -/
lemma cm8Rn2_cls_mul {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8Rn2_cls a ha * cm8Rn2_cls b hb = cm8Rn2_cls (a * b) (mul_ne_zero ha hb) := by
  rw [cm8Rn2_cls, cm8Rn2_cls, cm8Rn2_cls, ← QuotientGroup.mk_mul, Units.mk0_mul]

/-- Equal elements have equal classes. -/
lemma cm8Rn2_cls_congr {K : Type*} [Field K] {a b : K} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8Rn2_cls a ha = cm8Rn2_cls b hb := by
  subst h
  rfl

/-- Two nonzero elements have the same class modulo squares iff their product is a square. -/
lemma cm8Rn2_cls_eq_iff {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8Rn2_cls a ha = cm8Rn2_cls b hb ↔ IsSquare (a * b) := by
  have hinv : (cm8Rn2_cls b hb)⁻¹ = cm8Rn2_cls b hb :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, Units.modPow.pow_eq_one])
  rw [← cm8Rn2_cls_eq_one_iff (mul_ne_zero ha hb), ← cm8Rn2_cls_mul ha hb, mul_eq_one_iff_eq_inv,
    hinv]

/-! ### 4. The first component of the 2-descent homomorphism (for all curves `y² = cubic` with
`a₆ = 0`, that is, whose cubic has the root `0`) -/

/-- Evaluation at the root `0` of the cubic `f = X ^ 3 + a₂ X ^ 2 + a₄ X` of a curve with `a₆ = 0`,
as a ring homomorphism from `K[X] / (f)` to `K`. -/
noncomputable def cm8Rn2_ev {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (h0 : W.a₆ = 0) : W.A →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by
    rw [Polynomial.eval₂_id, WeierstrassCurve.Affine.eval_f, h0]; ring)

/-- The evaluation `cm8Rn2_ev` maps the class of a polynomial to its value at `0`. -/
lemma cm8Rn2_ev_mk {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (h0 : W.a₆ = 0)
    (p : Polynomial K) : cm8Rn2_ev W h0 (AdjoinRoot.mk W.f p) = p.eval 0 := by
  rw [cm8Rn2_ev, AdjoinRoot.lift_mk, Polynomial.eval₂_id]

/-- The first component of the 2-descent homomorphism of a curve `y² = x³ + a₂ x² + a₄ x`: the
composition of `μ` with the evaluation at the root `0`, with values in the nonzero elements of the
field modulo squares. -/
noncomputable def cm8Rn2_alpha {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] (h0 : W.a₆ = 0) :
    Multiplicative W.Point →* Units.modPow K 2 :=
  (Units.modPow.map (cm8Rn2_ev W h0 : W.A →* K) 2).comp WeierstrassCurve.Affine.μ

/-- The value of `cm8Rn2_alpha` at a point `(x, y)` with `f(x) ≠ 0` is the class of `x`. -/
lemma cm8Rn2_alpha_of_eval_f_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] (h0 : W.a₆ = 0)
    {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x ≠ 0) (hx : x ≠ 0) :
    cm8Rn2_alpha W h0 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) =
      cm8Rn2_cls x hx := by
  rw [cm8Rn2_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8Rn2_ev W h0 (AdjoinRoot.mk W.f (Polynomial.C x - Polynomial.X)) = x
  rw [cm8Rn2_ev_mk, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero]

/-- The value of `cm8Rn2_alpha` at a point `(x, y)` with `f(x) = 0` is the class of
`x + (x ^ 2 + a₂ x + a₄)`; in particular at `(0, 0)` it is the class of `a₄`. -/
lemma cm8Rn2_alpha_of_eval_f_eq_zero {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] (h0 : W.a₆ = 0)
    {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x = 0)
    (hx : x + (x ^ 2 + W.a₂ * x + W.a₄) ≠ 0) :
    cm8Rn2_alpha W h0 (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) =
      cm8Rn2_cls (x + (x ^ 2 + W.a₂ * x + W.a₄)) hx := by
  rw [cm8Rn2_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8Rn2_ev W h0 (AdjoinRoot.mk W.f (Polynomial.C x - Polynomial.X + W.fCofactor x)) =
    x + (x ^ 2 + W.a₂ * x + W.a₄)
  rw [cm8Rn2_ev_mk, WeierstrassCurve.Affine.fCofactor]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- If the first component `cm8Rn2_alpha` takes its values in a finite set `S` and every point of
its kernel is a double, then the subgroup of doubles has index at most the number of elements of
`S`. -/
lemma cm8Rn2_index_le_of_alpha {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] (h0 : W.a₆ = 0)
    (S : Set (Units.modPow K 2)) (hS : S.Finite)
    (hmem : ∀ P : W.Point, cm8Rn2_alpha W h0 (Multiplicative.ofAdd P) ∈ S)
    (hker : ∀ P : W.Point, cm8Rn2_alpha W h0 (Multiplicative.ofAdd P) = 1 →
      ∃ Q : W.Point, P = 2 • Q) :
    (nsmulAddMonoidHom (α := W.Point) 2).range.index ≤ S.ncard := by
  have hk : (cm8Rn2_alpha W h0).ker = (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup := by
    ext P'
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    rw [MonoidHom.mem_ker, Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range]
    simp only [nsmulAddMonoidHom_apply]
    constructor
    · intro hP
      obtain ⟨Q, hQ⟩ := hker P hP
      exact ⟨Q, hQ.symm⟩
    · rintro ⟨Q, rfl⟩
      rw [ofAdd_nsmul, map_pow, Units.modPow.pow_eq_one]
  have hc : Nat.card (cm8Rn2_alpha W h0).range =
      ((cm8Rn2_alpha W h0).range : Set (Units.modPow K 2)).ncard := rfl
  rw [← AddSubgroup.index_toSubgroup, ← hk, Subgroup.index_ker, hc]
  refine Set.ncard_le_ncard ?_ hS
  rintro _ ⟨P', rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  exact hmem P

/-! ### 5. Points killed by `2` and the rank (for all curves `y² = cubic`, respectively for all
finitely generated abelian groups) -/

/-- An affine point of a curve `y² = cubic` is killed by `2` iff its `y`-coordinate is `0`. -/
lemma cm8Rn2_two_nsmul_some_eq_zero_iff {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] {x y : K}
    (h : W.Nonsingular x y) :
    2 • WeierstrassCurve.Affine.Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
  constructor
  · rintro ⟨-, hy⟩
    have h2 : (2 : K) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp h2).resolve_left W.two_ne_zero
  · rintro rfl
    exact ⟨rfl, neg_zero.symm⟩

/-- If the subgroup of doubles of a finitely generated abelian group has index at most the number
of elements killed by `2`, and the latter number is not zero, then the group has rank zero. -/
lemma cm8Rn2_finrank_eq_zero_of_index_le (G : Type*) [AddCommGroup G] [IsAddFG G]
    (hk : Nat.card (nsmulAddMonoidHom (α := G) 2).ker ≠ 0)
    (h : (nsmulAddMonoidHom (α := G) 2).range.index ≤
      Nat.card (nsmulAddMonoidHom (α := G) 2).ker) :
    Module.finrank ℤ G = 0 := by
  rw [AddSubgroup.index_range_nsmul_of_fg G (n := 2) two_ne_zero] at h
  by_contra hne
  have h1 : 1 < 2 ^ Module.finrank ℤ G := Nat.one_lt_two_pow hne
  have h2 : 2 * Nat.card (nsmulAddMonoidHom (α := G) 2).ker ≤
      2 ^ Module.finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) 2).ker :=
    Nat.mul_le_mul_right _ h1
  omega

/-! ### 6. The curve `En2`: a quartic without rational points -/

/-- Modulo `16`, the equation `c ^ 2 = 2 a ^ 4 - 4 b ^ 4` forces `a` and `b` to be even. -/
lemma cm8Rn2_mod16 :
    ∀ a b c : ZMod 16, c ^ 2 = 2 * a ^ 4 - 4 * b ^ 4 → 8 * a = 0 ∧ 8 * b = 0 := by decide

/-- The quartic `v ^ 2 = 2 s ^ 4 - 4` has no rational point: in lowest terms `s = a / b` it gives
an integer solution of `c ^ 2 = 2 a ^ 4 - 4 b ^ 4`, which forces `a` and `b` to be even. -/
lemma cm8Rn2_quartic (s v : ℚ) : v ^ 2 ≠ 2 * s ^ 4 - 4 := by
  intro h
  have key : (v * (s.den : ℚ) ^ 2) ^ 2 = ((2 * s.num ^ 4 - 4 * (s.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num s]
    linear_combination ((s.den : ℚ) ^ 4) * h
  obtain ⟨c, hc⟩ := cm8Rn2_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : c ^ 2 = 2 * s.num ^ 4 - 4 * (s.den : ℤ) ^ 4 := by exact_mod_cast key
  have h16 : (c : ZMod 16) ^ 2 = 2 * (s.num : ZMod 16) ^ 4 - 4 * ((s.den : ℤ) : ZMod 16) ^ 4 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) keyZ
  obtain ⟨ha, hb⟩ := cm8Rn2_mod16 _ _ _ h16
  have ha' : (2 : ℤ) ∣ s.num := by
    have h1 : ((8 * s.num : ℤ) : ZMod 16) = 0 := by rw [Int.cast_mul]; exact ha
    have h2 : ((16 : ℕ) : ℤ) ∣ 8 * s.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    omega
  have hb' : (2 : ℤ) ∣ (s.den : ℤ) := by
    have h1 : ((8 * (s.den : ℤ) : ℤ) : ZMod 16) = 0 := by rw [Int.cast_mul]; exact hb
    have h2 : ((16 : ℕ) : ℤ) ∣ 8 * (s.den : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    omega
  exact absurd (s.isCoprime_num_den.isUnit_of_dvd' ha' hb') (by decide)

/-! ### 7. The curve `En2`: the descent -/

section cm8Rn2_descent

attribute [local instance] isElliptic_En2 cm8Rn2_isCharNeTwoNF_En2

/-- The Weierstrass equation of `En2` in explicit form. -/
lemma cm8Rn2_equation_iff (x y : ℚ) : En2.Equation x y ↔ y ^ 2 = x ^ 3 + 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 2 * x + 0 ↔ y ^ 2 = x ^ 3 + 2 * x
  constructor <;> intro h <;> linear_combination h

/-- The cubic `f = X ^ 3 + 2 X` of `En2`, evaluated at a rational number. -/
lemma cm8Rn2_eval_f (x : ℚ) : En2.f.eval x = x ^ 3 + 2 * x := by
  rw [WeierstrassCurve.Affine.eval_f]
  change x ^ 3 + 0 * x ^ 2 + 2 * x + 0 = x ^ 3 + 2 * x
  ring

/-- The only rational root of `f = X ^ 3 + 2 X` is `0`. -/
lemma cm8Rn2_eval_f_eq_zero_iff (x : ℚ) : En2.f.eval x = 0 ↔ x = 0 := by
  rw [cm8Rn2_eval_f]
  constructor
  · intro h
    have h' : x * (x ^ 2 + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (by positivity)
  · rintro rfl
    norm_num

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm8Rn2_nonsingular_T : En2.Nonsingular 0 0 :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    ((cm8Rn2_equation_iff 0 0).mpr (by norm_num))

/-- The `x`-coordinate of a rational point of `y² = x³ + 2x` other than `(0, 0)` is a nonzero
square or twice a nonzero square. -/
theorem cm8Rn2_x_class {x y : ℚ} (h : En2.Equation x y) (hx : x ≠ 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (x = u ^ 2 ∨ x = 2 * u ^ 2) := by
  have he := (cm8Rn2_equation_iff x y).mp h
  -- `x > 0` because `y² = x (x² + 2)`
  have hpos : 0 < x := by
    by_contra hneg
    have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hx
    nlinarith [sq_nonneg y, mul_neg_of_neg_of_pos hx' (by positivity : (0 : ℚ) < x ^ 2 + 2)]
  obtain ⟨u, hu, hxu | hxu | hxu | hxu⟩ :=
    cm8Rn2_rat_sq_class (α := 1) (β := 2) (z := y)
      (fun p hp h1 ↦ absurd (isUnit_of_dvd_one h1) hp.not_isUnit) (fun p _ h2 ↦ h2) hx
      (by rw [he, Int.cast_one, Int.cast_ofNat]; ring)
  · exact ⟨u, hu, Or.inl hxu⟩
  · exfalso
    have hu2 : 0 < u ^ 2 := by positivity
    linarith
  · exact ⟨u, hu, Or.inr hxu⟩
  · exfalso
    have hu2 : 0 < u ^ 2 := by positivity
    linarith

/-- A rational point of `y² = x³ + 2x` whose `x`-coordinate is a nonzero square is twice a
rational point. -/
theorem cm8Rn2_exists_two_smul {x y : ℚ} (h : En2.Nonsingular x y) (u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) :
    ∃ P : En2.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  have he := (cm8Rn2_equation_iff x y).mp h.1
  rw [hx] at he
  -- the parameter `t = y / u + u²` satisfies `2 t u² = t² - 2` and is, up to sign, a square or
  -- twice a square
  obtain ⟨t, s, ht0, hs0, h2', hs⟩ := cm8Rn2_param_class (b := 2) two_ne_zero
    (fun p _ hp2 ↦ hp2) hu (by exact_mod_cast he)
  have h2 : 2 * t * u ^ 2 = t ^ 2 - 2 := by exact_mod_cast h2'
  have ha₄ : En2.a₄ = 2 := rfl
  have h2a : 2 * t * u ^ 2 = t ^ 2 - En2.a₄ := by rw [ha₄]; exact h2
  -- `r = 1 / s`
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r * s = 1 := ⟨s⁻¹, inv_mul_cancel₀ hs0⟩
  rcases hs with hs | hs | hs | hs
  · -- `t = s²` is impossible: `(2 s u)² = 2 s⁴ - 4`
    exfalso
    rw [hs] at h2
    exact cm8Rn2_quartic s (2 * s * u) (by linear_combination 2 * h2)
  · -- `t = -s²`: then `-2 / t = 2 r²` with `r = 1 / s`
    refine cm8Rn2_two_smul_of_param_t rfl rfl h (s := r) hx h2a ht0 (Or.inr ?_)
    rw [hs, ha₄]
    linear_combination (-2 * (r * s + 1)) * hr
  · -- `t = 2 s²`
    exact cm8Rn2_two_smul_of_param_t rfl rfl h hx h2a ht0 (Or.inl hs)
  · -- `t = -2 s²` is impossible: `(2 r u)² = 2 r⁴ - 4` with `r = 1 / s`
    exfalso
    rw [hs] at h2
    refine cm8Rn2_quartic r (2 * r * u) ?_
    linear_combination (-(r ^ 4)) * h2 -
      (4 * r ^ 2 * u ^ 2 * (r * s + 1) + 4 * (r ^ 3 * s ^ 3 + r ^ 2 * s ^ 2 + r * s + 1)) * hr

/-- The value of the first component `cm8Rn2_alpha En2 rfl` at a point `(x, y)` with `x ≠ 0` is
the class of `x`. -/
lemma cm8Rn2_alpha_some_of_ne {x y : ℚ} (h : En2.Nonsingular x y) (hx : x ≠ 0) :
    cm8Rn2_alpha En2 rfl (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) =
      cm8Rn2_cls x hx :=
  cm8Rn2_alpha_of_eval_f_ne_zero En2 rfl h
    (fun h0 ↦ hx ((cm8Rn2_eval_f_eq_zero_iff x).mp h0)) hx

/-- The value of the first component `cm8Rn2_alpha En2 rfl` at the point `T = (0, 0)` is the
class of `2`. -/
lemma cm8Rn2_alpha_some_zero {y : ℚ} (h : En2.Nonsingular 0 y) :
    cm8Rn2_alpha En2 rfl (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some 0 y h)) =
      cm8Rn2_cls 2 two_ne_zero := by
  have hf : En2.f.eval 0 = 0 := (cm8Rn2_eval_f_eq_zero_iff 0).mpr rfl
  have e : (0 : ℚ) + (0 ^ 2 + En2.a₂ * 0 + En2.a₄) = 2 := by
    change (0 : ℚ) + (0 ^ 2 + 0 * 0 + 2) = 2
    norm_num
  rw [cm8Rn2_alpha_of_eval_f_eq_zero En2 rfl h hf (by rw [e]; exact two_ne_zero)]
  exact cm8Rn2_cls_congr e _ _

/-- A rational point in the kernel of the first component is a double. -/
lemma cm8Rn2_exists_two_smul_of_alpha_eq_one (P : En2.Point)
    (hP : cm8Rn2_alpha En2 rfl (Multiplicative.ofAdd P) = 1) : ∃ Q : En2.Point, P = 2 • Q := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, (nsmul_zero 2).symm⟩
  · by_cases hx : x = 0
    · subst hx
      rw [cm8Rn2_alpha_some_zero, cm8Rn2_cls_eq_one_iff] at hP
      exact absurd hP (by norm_num)
    · rw [cm8Rn2_alpha_some_of_ne h hx, cm8Rn2_cls_eq_one_iff] at hP
      obtain ⟨r, hr⟩ := hP
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hx (by rw [hr, mul_zero])
      obtain ⟨Q, hQ⟩ := cm8Rn2_exists_two_smul h r hr0 (by rw [hr, sq])
      exact ⟨Q, by convert hQ⟩

/-- The values of the first component are among the classes of `1` and `2`. -/
lemma cm8Rn2_alpha_mem (P : En2.Point) :
    cm8Rn2_alpha En2 rfl (Multiplicative.ofAdd P) ∈
      ({cm8Rn2_cls 1 one_ne_zero, cm8Rn2_cls 2 two_ne_zero} : Set (Units.modPow ℚ 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases P with _ | ⟨x, y, h⟩
  · left
    rw [show Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.zero : En2.Point) = 1 from rfl,
      map_one, eq_comm, cm8Rn2_cls_eq_one_iff]
    exact ⟨1, by norm_num⟩
  · by_cases hx : x = 0
    · subst hx
      right
      exact cm8Rn2_alpha_some_zero h
    · rw [cm8Rn2_alpha_some_of_ne h hx]
      obtain ⟨u, -, hxu | hxu⟩ := cm8Rn2_x_class h.1 hx
      · left
        rw [cm8Rn2_cls_eq_iff]
        exact ⟨u, by rw [hxu]; ring⟩
      · right
        rw [cm8Rn2_cls_eq_iff]
        exact ⟨2 * u, by rw [hxu]; ring⟩

/-- The subgroup of doubles has index at most `2` in the group of rational points of `En2`. -/
lemma cm8Rn2_index_le : (nsmulAddMonoidHom (α := En2.Point) 2).range.index ≤ 2 := by
  refine (cm8Rn2_index_le_of_alpha En2 rfl {cm8Rn2_cls 1 one_ne_zero, cm8Rn2_cls 2 two_ne_zero}
    (Set.toFinite _) cm8Rn2_alpha_mem cm8Rn2_exists_two_smul_of_alpha_eq_one).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  rw [Set.ncard_singleton]

/-- A rational point of `En2` is killed by `2` iff it is `0` or `T = (0, 0)`. -/
lemma cm8Rn2_two_nsmul_eq_zero_iff (P : En2.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = WeierstrassCurve.Affine.Point.some 0 0 cm8Rn2_nonsingular_T := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
  · rw [cm8Rn2_two_nsmul_some_eq_zero_iff En2 h]
    constructor
    · intro hy0
      subst hy0
      have hx : x = 0 := by
        have he := (cm8Rn2_equation_iff x 0).mp h.1
        apply (cm8Rn2_eval_f_eq_zero_iff x).mp
        rw [cm8Rn2_eval_f]
        linear_combination -he
      subst hx
      exact Or.inr rfl
    · rintro (h0 | h0)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
      · rw [WeierstrassCurve.Affine.Point.some.injEq] at h0
        exact h0.2

/-- The rational points of `En2` killed by `2` are `0` and `T = (0, 0)`. -/
lemma cm8Rn2_card_ker : Nat.card (nsmulAddMonoidHom (α := En2.Point) 2).ker = 2 := by
  have hset : ((nsmulAddMonoidHom (α := En2.Point) 2).ker : Set En2.Point) =
      {0, WeierstrassCurve.Affine.Point.some 0 0 cm8Rn2_nonsingular_T} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      cm8Rn2_two_nsmul_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := En2.Point) 2).ker =
      ((nsmulAddMonoidHom (α := En2.Point) 2).ker : Set En2.Point).ncard := rfl
  rw [h, hset, Set.ncard_pair (WeierstrassCurve.Affine.Point.some_ne_zero _).symm]

end cm8Rn2_descent

/-- The group of rational points of `En2` has rank zero: by the Mordell-Weil theorem the index of
the subgroup of doubles, which is at most `2`, is `2 ^ rank` times the number `2` of points killed
by `2`. -/
theorem finrank_point_En2 : Module.finrank ℤ En2.Point = 0 := by
  have hE : En2.IsElliptic := isElliptic_En2
  have hfg : IsAddFG En2.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  refine cm8Rn2_finrank_eq_zero_of_index_le En2.Point ?_ ?_
  · rw [cm8Rn2_card_ker]
    exact two_ne_zero
  · rw [cm8Rn2_card_ker]
    exact cm8Rn2_index_le

end OMACM8

end cm8Rn2_piece

section cm8Rn4_piece

namespace OMACM8

/-! Package cm8Rn4: the group of rational points of the curve `En4 : y² = x³ + 4x` has rank 0.

The two results of this file are

* `OMACM8.isElliptic_En4`: the curve is elliptic, its discriminant being `-4096`;
* `OMACM8.finrank_point_En4`: its group `Γ` of rational points has rank zero.

The proof of the second statement is a complete 2-descent. Let `T = (0, 0)`.

* The points killed by `2` are `0` and `T`, because `x ^ 2 + 4` has no rational root
  (`cm8Rn4_card_ker`).
* Composing the 2-descent homomorphism `μ` of the library with the evaluation at the rational root
  `0` of `X ^ 3 + 4 X` gives a homomorphism `cm8Rn4_alpha` from `Γ` to the nonzero rationals modulo
  squares. It maps `(x, y)` with `x ≠ 0` to the class of `x`, and `T` to the class of `4`, which
  is trivial.
* Its values are among the classes of `1` and `2` (`cm8Rn4_alpha_mem`): if `x ≠ 0` then `x > 0`
  and `x (x ^ 2 + 4)` is a square, so `x` is a square or twice a square (`cm8Rn4_x_class`, by the
  descent step `cm8Rn4_rat_sq_class`).
* Its kernel is `2 Γ` (`cm8Rn4_alpha_eq_one_iff`). The point `T` is twice `(2, 4)`. For a point
  `(x, y)` with `x = u ^ 2`, `u ≠ 0`, let `t = y / u + u ^ 2`, so that `2 t u ^ 2 = t ^ 2 - 4`.
  Then `2 t ((2 t) ^ 2 - 16)` is the square of `4 t u`, so `2 t` is, up to sign, a square or twice
  a square (`cm8Rn4_rat_sq_class` again). If `2 t = ± 2 s ^ 2`, then `± 2 (s ^ 4 - 4)` is the
  square of `2 s u ≠ 0`, which is impossible because its 2-adic valuation `1 + min (4 v(s)) 2` is
  odd (`cm8Rn4_sq_ne`). Hence `2 t = ± s ^ 2`, and then `c = s` or `c = 4 / s` satisfies
  `4 c ^ 2 u ^ 2 = c ^ 4 - 16`, which makes `(x, y)` twice the point with `x`-coordinate
  `c (2 u + c) / 2` (`cm8Rn4_two_smul_of_param`, through the criterion
  `WeierstrassCurve.Affine.exists_eq_two_smul_iff` of the library).
* Hence `2 Γ` has index at most `2` (`cm8Rn4_index_le`), and the Mordell-Weil theorem gives
  `2 ^ rank * 2 ≤ 2` (`AddSubgroup.index_range_nsmul_of_fg`), so the rank is `0`.

Lemmas that do not depend on the curve: `cm8Rn4_rat_sq_class` and the three lemmas before it
(these four are the lemmas of the same names of the package cm2Aa for `y² = x³ - 2x`),
`cm8Rn4_prime_dvd_two`, `cm8Rn4_exists_two_smul_of_coeffs` (the halving criterion of the library
in coefficient form, for any curve `y² = cubic` over a field), `cm8Rn4_cls` and its three lemmas
(as in the package cm2Ab), `cm8Rn4_index_range_nsmul_le` (the index of `2 G` is at most the number
of values of a homomorphism with kernel `2 G`, for any abelian group `G`) and
`cm8Rn4_finrank_eq_zero_of_index_le` (any finitely generated abelian group). -/


/-- The discriminant of `En4` is `-4096 = -2 ^ 12`. -/
lemma cm8Rn4_discr_En4 : En4.Δ = -4096 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `En4` is elliptic: its discriminant `-4096` is a unit of the rationals. -/
theorem isElliptic_En4 : En4.IsElliptic :=
  ⟨by rw [cm8Rn4_discr_En4]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- The curve `En4` has the form `y ^ 2 = cubic`. -/
theorem cm8Rn4_isCharNeTwoNF : (En4 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-! ### Rational numbers modulo squares -/

/-- A rational number whose square is an integer is an integer. -/
lemma cm8Rn4_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then `m` is, up to sign, a square or twice a square. -/
lemma cm8Rn4_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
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
lemma cm8Rn4_int_class_of_coprime {α β a b c : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) (hab : IsCoprime a b)
    (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ s : ℤ, a * b = s ^ 2 ∨ a * b = -s ^ 2 ∨ a * b = 2 * s ^ 2 ∨ a * b = -(2 * s ^ 2) := by
  refine cm8Rn4_int_sq_class h fun p hp hpm hpn ↦ ?_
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
lemma cm8Rn4_rat_sq_class {α β : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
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
  obtain ⟨c, hc⟩ := cm8Rn4_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
    exact_mod_cast key.symm
  obtain ⟨s, hs⟩ := cm8Rn4_int_class_of_coprime hα hβ x.isCoprime_num_den keyZ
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

/-- A prime number that divides a power of `2`, or the opposite of a power of `2`, divides `2`. -/
lemma cm8Rn4_prime_dvd_two {p n : ℤ} (hp : Prime p) (k : ℕ) (hn : n = 2 ^ k ∨ n = -2 ^ k)
    (h : p ∣ n) : p ∣ 2 := by
  rcases hn with rfl | rfl
  · exact hp.dvd_of_dvd_pow h
  · exact hp.dvd_of_dvd_pow (dvd_neg.mp h)

/-- The 2-adic valuation of `2 * (s ^ 4 - 4)` is `1 + min (4 v(s)) 2`, an odd number. -/
lemma cm8Rn4_padicValRat_two_mul {s : ℚ} (hs : s ≠ 0) (hs4 : s ^ 4 - 4 ≠ 0) :
    padicValRat 2 (2 * (s ^ 4 - 4)) = 1 + min (4 * padicValRat 2 s) 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 2) one_lt_two
  have h4 : padicValRat 2 (-4 : ℚ) = 2 := by
    rw [padicValRat.neg, show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]
    norm_num
  have hs4' : padicValRat 2 (s ^ 4) = 4 * padicValRat 2 s := by
    rw [padicValRat.pow]
    norm_num
  have hne : padicValRat 2 (s ^ 4) ≠ padicValRat 2 (-4 : ℚ) := by
    rw [hs4', h4]
    omega
  have hsum : s ^ 4 + (-4 : ℚ) ≠ 0 := by
    rw [← sub_eq_add_neg]
    exact hs4
  rw [padicValRat.mul two_ne_zero hs4, h2, sub_eq_add_neg,
    padicValRat.add_eq_min hsum (pow_ne_zero 4 hs) (by norm_num) hne, hs4', h4]

/-- Neither `2 * (s ^ 4 - 4)` nor its opposite is the square of a nonzero rational number
(for `s ≠ 0`): its 2-adic valuation is odd. -/
lemma cm8Rn4_sq_ne {s z : ℚ} (hs : s ≠ 0) (hz : z ≠ 0)
    (h : z ^ 2 = 2 * (s ^ 4 - 4) ∨ z ^ 2 = -(2 * (s ^ 4 - 4))) : False := by
  have hs4 : s ^ 4 - 4 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero, or_self] at h
    exact hz ((pow_eq_zero_iff two_ne_zero).mp h)
  have hv := cm8Rn4_padicValRat_two_mul hs hs4
  have hz2 : padicValRat 2 (z ^ 2) = 2 * padicValRat 2 z := by
    rw [padicValRat.pow]
    norm_num
  rcases h with h | h
  · rw [h, hv] at hz2
    omega
  · rw [h, padicValRat.neg, hv] at hz2
    omega

/-! ### The equation of the curve -/

/-- The Weierstrass equation of `En4` in explicit form. -/
lemma cm8Rn4_equation_iff (x y : ℚ) : En4.Equation x y ↔ y ^ 2 = x ^ 3 + 4 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 4 * x + 0 ↔ y ^ 2 = x ^ 3 + 4 * x
  constructor <;> intro h <;> linear_combination h

/-- The `x`-coordinate of a rational point of `y² = x³ + 4x` other than `(0, 0)` is a nonzero
square or twice a nonzero square. -/
theorem cm8Rn4_x_class {x y : ℚ} (h : En4.Equation x y) (hx : x ≠ 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (x = u ^ 2 ∨ x = 2 * u ^ 2) := by
  have he := (cm8Rn4_equation_iff x y).mp h
  have hpos : 0 < x := by
    by_contra hneg
    have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hx
    nlinarith [sq_nonneg y, mul_pos (neg_pos.mpr hx') (by positivity : (0 : ℚ) < x ^ 2 + 4)]
  obtain ⟨u, hu, hxu | hxu | hxu | hxu⟩ :=
    cm8Rn4_rat_sq_class (α := 1) (β := 4) (z := y)
      (fun p hp ↦ cm8Rn4_prime_dvd_two hp 0 (Or.inl (by norm_num)))
      (fun p hp ↦ cm8Rn4_prime_dvd_two hp 2 (Or.inl (by norm_num))) hx
      (by rw [he]; push_cast; ring)
  · exact ⟨u, hu, Or.inl hxu⟩
  · exfalso
    have hu2 : 0 < u ^ 2 := by positivity
    rw [hxu] at hpos
    linarith
  · exact ⟨u, hu, Or.inr hxu⟩
  · exfalso
    have hu2 : 0 < u ^ 2 := by positivity
    rw [hxu] at hpos
    linarith

/-! ### Halving -/

/-- The halving criterion of the library in coefficient form, for any curve `y² = cubic` over a
field: the point `(x, y)` is twice a rational point as soon as
`(X - ξ) ^ 2 * (X - x) = f - (l * X + m) ^ 2` for some `ξ`, `l`, `m`; the three hypotheses are the
coefficients of this identity. -/
lemma cm8Rn4_exists_two_smul_of_coeffs {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] {x y : K}
    (h : W.Nonsingular x y) {ξ l m : K} (c2 : l ^ 2 - W.a₂ - 2 * ξ - x = 0)
    (c1 : ξ ^ 2 + 2 * ξ * x - W.a₄ + 2 * l * m = 0) (c0 : m ^ 2 - W.a₆ - ξ ^ 2 * x = 0) :
    ∃ P : W.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  rw [WeierstrassCurve.Affine.exists_eq_two_smul_iff]
  refine ⟨ξ, l, m, ?_⟩
  -- the difference of the two sides of the polynomial identity
  have key : (Polynomial.X - Polynomial.C ξ) ^ 2 * (Polynomial.X - Polynomial.C x) -
        (W.f - (Polynomial.C l * Polynomial.X + Polynomial.C m) ^ 2) =
      Polynomial.C (l ^ 2 - W.a₂ - 2 * ξ - x) * Polynomial.X ^ 2 +
        Polynomial.C (ξ ^ 2 + 2 * ξ * x - W.a₄ + 2 * l * m) * Polynomial.X +
        Polynomial.C (m ^ 2 - W.a₆ - ξ ^ 2 * x) := by
    simp only [WeierstrassCurve.Affine.f, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [← sub_eq_zero, key, c2, c1, c0]
  simp only [map_zero, zero_mul, add_zero]

/-- Halving criterion for `En4` in coordinates: the point `(x, y)` is twice a rational point as
soon as `(X - ξ) ^ 2 * (X - x) = X ^ 3 + 4 * X - (l * X + m) ^ 2` for some rational `ξ`, `l`, `m`;
the three hypotheses are the coefficients of this identity. -/
lemma cm8Rn4_En4_two_smul_of_coeffs {x y : ℚ} (h : En4.Nonsingular x y) {ξ l m : ℚ}
    (c2 : l ^ 2 - 2 * ξ - x = 0) (c1 : ξ ^ 2 + 2 * ξ * x - 4 + 2 * l * m = 0)
    (c0 : m ^ 2 - ξ ^ 2 * x = 0) :
    ∃ P : En4.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  haveI := cm8Rn4_isCharNeTwoNF
  haveI := isElliptic_En4
  refine cm8Rn4_exists_two_smul_of_coeffs En4 h (ξ := ξ) (l := l) (m := m) ?_ ?_ ?_
  · change l ^ 2 - 0 - 2 * ξ - x = 0
    linear_combination c2
  · change ξ ^ 2 + 2 * ξ * x - 4 + 2 * l * m = 0
    exact c1
  · change m ^ 2 - 0 - ξ ^ 2 * x = 0
    linear_combination c0

/-- Halving criterion: a rational point of `y² = x³ + 4x` with `x = u²` is twice a rational point
as soon as `4 c² u² = c⁴ - 16` for some rational `c`. -/
lemma cm8Rn4_two_smul_of_param {x y : ℚ} (h : En4.Nonsingular x y) {u c : ℚ}
    (hx : x = u ^ 2) (hc : 4 * c ^ 2 * u ^ 2 = c ^ 4 - 16) :
    ∃ P : En4.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  -- `ξ = c (2 u + c) / 2`, `l = u + c`, `m = -(ξ u)`
  refine cm8Rn4_En4_two_smul_of_coeffs h (ξ := c * (2 * u + c) / 2) (l := u + c)
    (m := -(c * (2 * u + c) / 2 * u)) ?_ ?_ ?_
  · rw [hx]; ring
  · rw [hx]; linear_combination (-1 / 4 : ℚ) * hc
  · rw [hx]; ring

/-- The point `(0, 0)` of `En4` is twice a rational point (namely `(2, 4)`). -/
lemma cm8Rn4_exists_two_smul_zero {y : ℚ} (h : En4.Nonsingular 0 y) :
    ∃ P : En4.Point, WeierstrassCurve.Affine.Point.some 0 y h = 2 • P :=
  cm8Rn4_En4_two_smul_of_coeffs h (ξ := 2) (l := 2) (m := 0) (by norm_num) (by norm_num)
    (by norm_num)

/-- A rational point of `y² = x³ + 4x` whose `x`-coordinate is a nonzero square is twice a
rational point. -/
theorem cm8Rn4_exists_two_smul {x y : ℚ} (h : En4.Nonsingular x y) (u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) :
    ∃ P : En4.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  have he := (cm8Rn4_equation_iff x y).mp h.1
  rw [hx] at he
  -- `t = w + u²` with `w = y / u`, so that `w² = u⁴ + 4` and `t - 4 / t = 2 u²`
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = y / u + u ^ 2 := ⟨_, rfl⟩
  have h2 : 2 * t * u ^ 2 = t ^ 2 - 4 := by
    rw [ht]
    field_simp
    linear_combination -he
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at h2
  -- `2 t ((2 t)² - 16) = (4 t u)²`, hence `2 t` is, up to sign, a square or twice a square
  obtain ⟨s, hs0, hs⟩ := cm8Rn4_rat_sq_class (α := 1) (β := -16) (x := 2 * t) (z := 4 * t * u)
    (fun p hp ↦ cm8Rn4_prime_dvd_two hp 0 (Or.inl (by norm_num)))
    (fun p hp ↦ cm8Rn4_prime_dvd_two hp 4 (Or.inr (by norm_num)))
    (mul_ne_zero two_ne_zero ht0) (by push_cast; linear_combination (8 * t) * h2)
  have hz : 2 * s * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs0) hu
  rcases hs with hs | hs | hs | hs
  · -- `2 t = s²`: the parameter is `s`
    refine cm8Rn4_two_smul_of_param h (c := s) hx ?_
    have ht' : t = s ^ 2 / 2 := by linarith
    rw [ht'] at h2
    linear_combination 4 * h2
  · -- `2 t = -s²`: the parameter is `4 / s`
    refine cm8Rn4_two_smul_of_param h (c := 4 / s) hx ?_
    have ht' : t = -s ^ 2 / 2 := by linarith
    rw [ht'] at h2
    field_simp
    linear_combination (-64 : ℚ) * h2
  · -- `2 t = 2 s²` is impossible: `(2 s u)² = 2 (s⁴ - 4)`
    exfalso
    have ht' : t = s ^ 2 := by linarith
    rw [ht'] at h2
    exact cm8Rn4_sq_ne hs0 hz (Or.inl (by linear_combination 2 * h2))
  · -- `2 t = -2 s²` is impossible: `(2 s u)² = -2 (s⁴ - 4)`
    exfalso
    have ht' : t = -s ^ 2 := by linarith
    rw [ht'] at h2
    exact cm8Rn4_sq_ne hs0 hz (Or.inr (by linear_combination (-2) * h2))

/-! ### Classes of rational numbers modulo squares -/

/-- The class of a nonzero rational number in the group of nonzero rationals modulo squares. -/
def cm8Rn4_cls (q : ℚ) (hq : q ≠ 0) : Units.modPow ℚ 2 :=
  QuotientGroup.mk (Units.mk0 q hq)

/-- The class of a nonzero rational number is trivial iff the number is a square. -/
lemma cm8Rn4_cls_eq_one_iff {q : ℚ} (hq : q ≠ 0) : cm8Rn4_cls q hq = 1 ↔ IsSquare q :=
  Units.modPow.mk_eq_one_iff_isSquare

/-- The class of a product is the product of the classes. -/
lemma cm8Rn4_cls_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8Rn4_cls a ha * cm8Rn4_cls b hb = cm8Rn4_cls (a * b) (mul_ne_zero ha hb) := by
  rw [cm8Rn4_cls, cm8Rn4_cls, cm8Rn4_cls, ← QuotientGroup.mk_mul, Units.mk0_mul]

/-- Two nonzero rationals have the same class modulo squares iff their product is a square. -/
lemma cm8Rn4_cls_eq_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8Rn4_cls a ha = cm8Rn4_cls b hb ↔ IsSquare (a * b) := by
  have hinv : (cm8Rn4_cls b hb)⁻¹ = cm8Rn4_cls b hb :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, Units.modPow.pow_eq_one])
  rw [← cm8Rn4_cls_eq_one_iff (mul_ne_zero ha hb), ← cm8Rn4_cls_mul ha hb, mul_eq_one_iff_eq_inv,
    hinv]

/-! ### The index of the doubles and the rank of a finitely generated abelian group -/

/-- If a homomorphism from an abelian group `G` has the subgroup of doubles `2 G` as its kernel
and takes its values in a finite set `S`, then the index of `2 G` is at most the number of
elements of `S`. -/
lemma cm8Rn4_index_range_nsmul_le {G H : Type*} [AddCommGroup G] [Group H]
    (φ : Multiplicative G →* H)
    (hker : ∀ P : G, φ (Multiplicative.ofAdd P) = 1 ↔ ∃ Q : G, P = 2 • Q)
    {S : Set H} (hS : S.Finite) (hmem : ∀ P : G, φ (Multiplicative.ofAdd P) ∈ S) :
    (nsmulAddMonoidHom (α := G) 2).range.index ≤ S.ncard := by
  have hk : φ.ker = (nsmulAddMonoidHom (α := G) 2).range.toSubgroup := by
    ext P'
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    rw [MonoidHom.mem_ker, hker, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
      AddMonoidHom.mem_range]
    simp only [nsmulAddMonoidHom_apply]
    exact exists_congr fun Q ↦ eq_comm
  have hsub : (φ.range : Set H) ⊆ S := by
    rintro _ ⟨P', rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    exact hmem P
  have hcard : Nat.card φ.range = (φ.range : Set H).ncard := rfl
  rw [← AddSubgroup.index_toSubgroup, ← hk, Subgroup.index_ker, hcard]
  exact Set.ncard_le_ncard hsub hS

/-- A finitely generated abelian group has rank zero as soon as the index of its subgroup of
doubles is at most the number of its elements killed by `2` (a number which is not zero, since
there are finitely many of them; here this is a hypothesis). -/
lemma cm8Rn4_finrank_eq_zero_of_index_le (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    (h0 : Nat.card (nsmulAddMonoidHom (α := G) 2).ker ≠ 0)
    (h : (nsmulAddMonoidHom (α := G) 2).range.index ≤
      Nat.card (nsmulAddMonoidHom (α := G) 2).ker) :
    Module.finrank ℤ G = 0 := by
  rw [AddSubgroup.index_range_nsmul_of_fg G two_ne_zero] at h
  by_contra hne
  have h2 : 2 ^ 1 ≤ 2 ^ Module.finrank ℤ G :=
    Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hne)
  have h3 := Nat.mul_le_mul_right (Nat.card (nsmulAddMonoidHom (α := G) 2).ker) h2
  omega

section cm8Rn4_descent

attribute [local instance] isElliptic_En4 cm8Rn4_isCharNeTwoNF

/-! ### Elementary facts on the cubic -/

/-- The cubic `f = X ^ 3 + 4 X` of `En4`, evaluated at a rational number. -/
lemma cm8Rn4_eval_f (x : ℚ) : En4.f.eval x = x ^ 3 + 4 * x := by
  rw [WeierstrassCurve.Affine.eval_f]
  change x ^ 3 + 0 * x ^ 2 + 4 * x + 0 = x ^ 3 + 4 * x
  ring

/-- The only rational root of `f = X ^ 3 + 4 X` is `0`. -/
lemma cm8Rn4_eval_f_eq_zero_iff (x : ℚ) : En4.f.eval x = 0 ↔ x = 0 := by
  rw [cm8Rn4_eval_f]
  constructor
  · intro h
    have h' : x * (x ^ 2 + 4) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (by positivity)
  · rintro rfl
    norm_num

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm8Rn4_nonsingular_T : En4.Nonsingular 0 0 :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    ((cm8Rn4_equation_iff 0 0).mpr (by norm_num))

/-! ### The descent homomorphism -/

/-- Evaluation at the rational root `0` of `f = X ^ 3 + 4 X`, as a ring homomorphism from
`ℚ[X] / (f)` to `ℚ`. -/
noncomputable def cm8Rn4_ev : En4.A →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) 0 (by rw [Polynomial.eval₂_id, cm8Rn4_eval_f]; norm_num)

/-- The homomorphism `cm8Rn4_ev` maps the class of a polynomial to its value at `0`. -/
lemma cm8Rn4_ev_mk (p : Polynomial ℚ) : cm8Rn4_ev (AdjoinRoot.mk En4.f p) = p.eval 0 := by
  rw [cm8Rn4_ev, AdjoinRoot.lift_mk, Polynomial.eval₂_id]

/-- The first component of the 2-descent homomorphism: a point `(x, y)` with `x ≠ 0` goes to the
class of `x` modulo squares, and `(0, 0)` goes to the class of `4`, which is trivial. -/
noncomputable def cm8Rn4_alpha : Multiplicative En4.Point →* Units.modPow ℚ 2 :=
  (Units.modPow.map (cm8Rn4_ev : En4.A →* ℚ) 2).comp WeierstrassCurve.Affine.μ

/-- The value of `cm8Rn4_alpha` at a point `(x, y)` with `x ≠ 0` is the class of `x`. -/
lemma cm8Rn4_alpha_some_of_ne {x y : ℚ} (h : En4.Nonsingular x y) (hx : x ≠ 0) :
    cm8Rn4_alpha (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) =
      cm8Rn4_cls x hx := by
  have hf : En4.f.eval x ≠ 0 := fun h0 ↦ hx ((cm8Rn4_eval_f_eq_zero_iff x).mp h0)
  rw [cm8Rn4_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8Rn4_ev (AdjoinRoot.mk En4.f (Polynomial.C x - Polynomial.X)) = x
  rw [cm8Rn4_ev_mk, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero]

/-- The value of `cm8Rn4_alpha` at the point `T = (0, 0)` is the class of `4`. -/
lemma cm8Rn4_alpha_some_zero {y : ℚ} (h : En4.Nonsingular 0 y) :
    cm8Rn4_alpha (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some 0 y h)) =
      cm8Rn4_cls 4 (by norm_num) := by
  have hf : En4.f.eval 0 = 0 := (cm8Rn4_eval_f_eq_zero_iff 0).mpr rfl
  rw [cm8Rn4_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8Rn4_ev (AdjoinRoot.mk En4.f
    (Polynomial.C 0 - Polynomial.X + En4.fCofactor 0)) = 4
  rw [cm8Rn4_ev_mk, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, WeierstrassCurve.Affine.eval_fCofactor_self]
  change (0 : ℚ) - 0 + (3 * 0 ^ 2 + 2 * 0 * 0 + 4) = 4
  norm_num

/-- The kernel of `cm8Rn4_alpha` is the subgroup of doubles. -/
lemma cm8Rn4_alpha_eq_one_iff (P : En4.Point) :
    cm8Rn4_alpha (Multiplicative.ofAdd P) = 1 ↔ ∃ Q : En4.Point, P = 2 • Q := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, (nsmul_zero 2).symm⟩
    · by_cases hx : x = 0
      · subst hx
        exact cm8Rn4_exists_two_smul_zero h
      · rw [cm8Rn4_alpha_some_of_ne h hx, cm8Rn4_cls_eq_one_iff] at hP
        obtain ⟨r, hr⟩ := hP
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact hx (by rw [hr, mul_zero])
        exact cm8Rn4_exists_two_smul h r hr0 (by rw [hr, sq])
  · rintro ⟨Q, rfl⟩
    rw [ofAdd_nsmul, map_pow, Units.modPow.pow_eq_one]

/-- The values of `cm8Rn4_alpha` are among the classes of `1` and `2`. -/
lemma cm8Rn4_alpha_mem (P : En4.Point) :
    cm8Rn4_alpha (Multiplicative.ofAdd P) ∈
      ({cm8Rn4_cls 1 one_ne_zero, cm8Rn4_cls 2 two_ne_zero} : Set (Units.modPow ℚ 2)) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases P with _ | ⟨x, y, h⟩
  · left
    rw [show Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.zero : En4.Point) = 1 from rfl,
      map_one, eq_comm, cm8Rn4_cls_eq_one_iff]
    exact ⟨1, by norm_num⟩
  · by_cases hx : x = 0
    · subst hx
      left
      rw [cm8Rn4_alpha_some_zero h, cm8Rn4_cls_eq_iff]
      exact ⟨2, by norm_num⟩
    · rw [cm8Rn4_alpha_some_of_ne h hx]
      obtain ⟨u, -, hxu | hxu⟩ := cm8Rn4_x_class h.1 hx
      · left
        rw [cm8Rn4_cls_eq_iff]
        exact ⟨u, by rw [hxu]; ring⟩
      · right
        rw [cm8Rn4_cls_eq_iff]
        exact ⟨2 * u, by rw [hxu]; ring⟩

/-- The subgroup of doubles has index at most `2` in the group of rational points of `En4`: it is
the kernel of `cm8Rn4_alpha`, which takes at most two values. -/
lemma cm8Rn4_index_le : (nsmulAddMonoidHom (α := En4.Point) 2).range.index ≤ 2 := by
  refine (cm8Rn4_index_range_nsmul_le cm8Rn4_alpha cm8Rn4_alpha_eq_one_iff (Set.toFinite _)
    cm8Rn4_alpha_mem).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  rw [Set.ncard_singleton]

/-- A rational point of `En4` is killed by `2` iff it is `0` or `T = (0, 0)`. -/
lemma cm8Rn4_two_nsmul_eq_zero_iff (P : En4.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = WeierstrassCurve.Affine.Point.some 0 0 cm8Rn4_nonsingular_T := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
  · rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rintro ⟨-, hy⟩
      have hy0 : y = 0 := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF] at hy
        linarith
      subst hy0
      have hx : x = 0 := by
        have he := (cm8Rn4_equation_iff x 0).mp h.1
        apply (cm8Rn4_eval_f_eq_zero_iff x).mp
        rw [cm8Rn4_eval_f]
        linear_combination -he
      subst hx
      exact Or.inr rfl
    · rintro (h0 | h0)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
      · rw [WeierstrassCurve.Affine.Point.some.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact ⟨rfl, by rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num⟩

/-- The rational points of `En4` killed by `2` are `0` and `T = (0, 0)`. -/
lemma cm8Rn4_card_ker : Nat.card (nsmulAddMonoidHom (α := En4.Point) 2).ker = 2 := by
  have hset : ((nsmulAddMonoidHom (α := En4.Point) 2).ker : Set En4.Point) =
      {0, WeierstrassCurve.Affine.Point.some 0 0 cm8Rn4_nonsingular_T} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      cm8Rn4_two_nsmul_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := En4.Point) 2).ker =
      ((nsmulAddMonoidHom (α := En4.Point) 2).ker : Set En4.Point).ncard := rfl
  rw [h, hset, Set.ncard_pair (WeierstrassCurve.Affine.Point.some_ne_zero _).symm]

end cm8Rn4_descent

/-- The group of rational points of `En4` has rank zero: by the Mordell-Weil theorem the index of
the subgroup of doubles, which is at most `2`, is `2 ^ rank` times the number `2` of points killed
by `2`. -/
theorem finrank_point_En4 : Module.finrank ℤ En4.Point = 0 := by
  haveI := isElliptic_En4
  haveI : AddGroup.FG En4.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  refine cm8Rn4_finrank_eq_zero_of_index_le En4.Point ?_ ?_
  · rw [cm8Rn4_card_ker]
    exact two_ne_zero
  · rw [cm8Rn4_card_ker]
    exact cm8Rn4_index_le

end OMACM8

end cm8Rn4_piece

section cm8R8_piece

namespace OMACM8

/-! Package R8: the group of rational points of the curve `y² = x³ - 8x` has rank zero.

The two results of this file are

* `OMACM8.isElliptic_E8`: the curve is elliptic, its discriminant being `32768 = 2 ^ 15`;
* `OMACM8.finrank_point_E8`: its group `Γ` of rational points has rank zero.

The proof of the second statement is a complete 2-descent, resting on the Mordell-Weil theorem and
on the 2-descent homomorphism `μ` of the library `OMAMW`. Let `T = (0, 0)`.

* The points killed by `2` are `0` and `T`, because `8` is not a rational square
  (`cm8R8_card_ker`).
* Composing `μ` with the evaluation at the rational root `0` of `X ^ 3 - 8 X` gives a homomorphism
  `cm8R8_alpha` from `Γ` to the nonzero rationals modulo squares. It maps `(x, y)` with `x ≠ 0` to
  the class of `x`, and `T` to the class of `-8`, which is the class of `-2`.
* The `x`-coordinate of a rational point with `x ≠ 0` is a square or `-2` times a square
  (`cm8R8_x_class`). Indeed `y ^ 2 = x * (x ^ 2 - 8)` shows that `x` is, up to sign, a square or
  twice a square (`cm8R8_rat_sq_class`: write `x = a / b` in lowest terms; then
  `a * b * (a ^ 2 - 8 * b ^ 2)` is a square of integers and `2` is the only prime that can divide
  both `a * b` and `a ^ 2 - 8 * b ^ 2`). The class of `-1` does not occur because the quartic
  `w ^ 2 = 8 - u ^ 4` has no rational point, and the class of `2` does not occur because the
  quartic `w ^ 2 = 2 * u ^ 4 - 4` has no rational point: in both cases the integer equation
  obtained by clearing denominators forces, modulo `16`, the numerator and the denominator of `u`
  to be even (`cm8R8_quartic_no_rat_point`, `cm8R8_even_of_zmod16`). Hence the image of
  `cm8R8_alpha` has at most two elements (`cm8R8_card_range_le`).
* The kernel of `cm8R8_alpha` is `2 Γ` (`cm8R8_alpha_eq_one_iff`): a point `(x, y)` of the kernel
  has `x = u ^ 2` with `u ≠ 0`, and such a point is a double (`cm8R8_exists_two_smul`). Indeed,
  with `w = y / u` and `t = w + u ^ 2` one has `w ^ 2 = u ^ 4 - 8` and
  `2 * t * u ^ 2 = t ^ 2 + 8`, so `t > 0` and `t * (2 * t ^ 2 + 16)` is the square of `2 * t * u`;
  by `cm8R8_rat_sq_class` again, `t = s ^ 2` or `t = 2 * s ^ 2`. In both cases there is a rational
  `s` with `s ^ 2 * u ^ 2 = s ^ 4 + 2` (replace `s` by `2 / s` in the first case), and then
  `ξ = 2 s ^ 2 + 2 s u`, `l = 2 s + u`, `m = -(ξ u)` satisfy the polynomial identity
  `(X - ξ) ^ 2 * (X - x) = X ^ 3 - 8 X - (l X + m) ^ 2` of
  `WeierstrassCurve.Affine.exists_eq_two_smul_iff` (`cm8R8_two_smul_of_param`, a special case of
  `cm8R8_two_smul_of_param_general`).
* Hence `2 Γ` has index at most `2` (`cm8R8_index_le`). By the Mordell-Weil theorem this index is
  `2 ^ rank` times the number `2` of points killed by `2`
  (`AddSubgroup.index_range_nsmul_of_fg`), hence the rank is `0`
  (`cm8R8_finrank_eq_zero_of_index_le`).

The following helpers do not depend on the curve `E8`: `cm8R8_rat_eq_int_of_sq_eq_int`,
`cm8R8_int_sq_class`, `cm8R8_int_class_of_coprime`, `cm8R8_rat_sq_class` (classes of `x` modulo
squares when `x * (α * x ^ 2 + β)` is a square), `cm8R8_quartic_no_rat_point` and
`cm8R8_even_of_zmod16` (a quartic `w ^ 2 = p * u ^ 4 + q` without points modulo `16` has no
rational point), `cm8R8_finrank_eq_zero_of_index_le` (rank zero from the index of the subgroup of
doubles), `cm8R8_cls` and its three lemmas (classes of rational numbers modulo squares), and
`cm8R8_two_smul_of_param_general` (halving criterion on any curve `y² = x³ + b x`).
-/

-- The elliptic curve `y² = x³ - 8x` over the rationals.

/-- The discriminant of `E8` is `32768 = 2 ^ 15`. -/
lemma cm8R8_discr_E8 : E8.Δ = 32768 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `E8` is elliptic: its discriminant `32768` is a unit of the rationals. -/
theorem isElliptic_E8 : E8.IsElliptic :=
  ⟨by rw [cm8R8_discr_E8]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- The curve `E8` has the form `y ^ 2 = cubic`. -/
theorem cm8R8_isCharNeTwoNF : (E8 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-! ### Elementary arithmetic -/

/-- A rational number whose square is an integer is an integer. -/
lemma cm8R8_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then `m` is, up to sign, a square or twice a square. -/
lemma cm8R8_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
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
lemma cm8R8_int_class_of_coprime {α β a b c : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
    (hβ : ∀ p : ℤ, Prime p → p ∣ β → p ∣ 2) (hab : IsCoprime a b)
    (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ s : ℤ, a * b = s ^ 2 ∨ a * b = -s ^ 2 ∨ a * b = 2 * s ^ 2 ∨ a * b = -(2 * s ^ 2) := by
  refine cm8R8_int_sq_class h fun p hp hpm hpn ↦ ?_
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
lemma cm8R8_rat_sq_class {α β : ℤ} (hα : ∀ p : ℤ, Prime p → p ∣ α → p ∣ 2)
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
  obtain ⟨c, hc⟩ := cm8R8_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
    exact_mod_cast key.symm
  obtain ⟨s, hs⟩ := cm8R8_int_class_of_coprime hα hβ x.isCoprime_num_den keyZ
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

/-- If every integer solution of `c ^ 2 = p * a ^ 4 + q * b ^ 4` has `a` and `b` even, then the
quartic `w ^ 2 = p * u ^ 4 + q` has no rational point. -/
lemma cm8R8_quartic_no_rat_point {p q : ℤ}
    (h : ∀ a b c : ℤ, c ^ 2 = p * a ^ 4 + q * b ^ 4 → 2 ∣ a ∧ 2 ∣ b) (u w : ℚ) :
    w ^ 2 ≠ p * u ^ 4 + q := by
  intro hw
  -- clear denominators: with `u = a / b` in lowest terms, `p * a ^ 4 + q * b ^ 4` is the square
  -- of the rational number `w * b ^ 2`, which is therefore an integer
  have hn : (u.num : ℚ) = u * (u.den : ℚ) := (Rat.mul_den_eq_num u).symm
  have key : (w * (u.den : ℚ) ^ 2) ^ 2 = ((p * u.num ^ 4 + q * (u.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    push_cast
    rw [hn]
    linear_combination ((u.den : ℚ) ^ 4) * hw
  obtain ⟨c, hc⟩ := cm8R8_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  obtain ⟨h1, h2⟩ := h u.num u.den c (by exact_mod_cast key)
  exact Int.prime_two.not_isUnit (u.isCoprime_num_den.isUnit_of_dvd' h1 h2)

/-- A criterion modulo `16` for the hypothesis of `cm8R8_quartic_no_rat_point`: it is enough that
every solution of `c ^ 2 = p * a ^ 4 + q * b ^ 4` modulo `16` has `a` and `b` even. -/
lemma cm8R8_even_of_zmod16 {p q : ℤ}
    (h16 : ∀ a b c : ZMod 16, c ^ 2 = (p : ZMod 16) * a ^ 4 + (q : ZMod 16) * b ^ 4 →
      8 * a = 0 ∧ 8 * b = 0)
    (a b c : ℤ) (h : c ^ 2 = p * a ^ 4 + q * b ^ 4) : 2 ∣ a ∧ 2 ∣ b := by
  have hz : (c : ZMod 16) ^ 2 =
      (p : ZMod 16) * (a : ZMod 16) ^ 4 + (q : ZMod 16) * (b : ZMod 16) ^ 4 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) h
  obtain ⟨h1, h2⟩ := h16 _ _ _ hz
  have e : ∀ n : ℤ, 8 * (n : ZMod 16) = 0 → 2 ∣ n := by
    intro n hn
    have h8 : ((8 * n : ℤ) : ZMod 16) = 0 := by
      push_cast
      exact hn
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h8
    omega
  exact ⟨e a h1, e b h2⟩

/-- The quartic `w ^ 2 = 8 - u ^ 4` has no rational point: modulo `16`, the fourth powers are `0`
and `1`, the squares are `0`, `1`, `4`, `9`, and `8 * b ^ 4 - a ^ 4` is a square only if `a` and
`b` are even. -/
lemma cm8R8_quartic_neg_one_eight (u w : ℚ) : w ^ 2 ≠ 8 - u ^ 4 := by
  have h := cm8R8_quartic_no_rat_point (p := -1) (q := 8)
    (cm8R8_even_of_zmod16 (by decide)) u w
  intro hw
  exact h (by rw [hw]; push_cast; ring)

/-- The quartic `w ^ 2 = 2 * u ^ 4 - 4` has no rational point: modulo `16`,
`2 * a ^ 4 - 4 * b ^ 4` is a square only if `a` and `b` are even. -/
lemma cm8R8_quartic_two_neg_four (u w : ℚ) : w ^ 2 ≠ 2 * u ^ 4 - 4 := by
  have h := cm8R8_quartic_no_rat_point (p := 2) (q := -4)
    (cm8R8_even_of_zmod16 (by decide)) u w
  intro hw
  exact h (by rw [hw]; push_cast; ring)

/-- A finitely generated abelian group in which the index of the subgroup of doubles is at most
the (nonzero) number of elements killed by `2` has rank zero: the index is `2 ^ rank` times that
number. -/
lemma cm8R8_finrank_eq_zero_of_index_le (G : Type*) [AddCommGroup G] [IsAddFG G]
    (hk : Nat.card (nsmulAddMonoidHom (α := G) 2).ker ≠ 0)
    (h : (nsmulAddMonoidHom (α := G) 2).range.index ≤
      Nat.card (nsmulAddMonoidHom (α := G) 2).ker) :
    Module.finrank ℤ G = 0 := by
  rw [AddSubgroup.index_range_nsmul_of_fg G (n := 2) two_ne_zero] at h
  by_contra hne
  have h1 : 2 ^ 1 ≤ 2 ^ Module.finrank ℤ G :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hne)
  have h2 := Nat.mul_le_mul_right (Nat.card (nsmulAddMonoidHom (α := G) 2).ker) h1
  have h3 := Nat.pos_of_ne_zero hk
  omega

/-! ### Classes of rational numbers modulo squares -/

/-- The class of a nonzero rational number in the group of nonzero rationals modulo squares. -/
def cm8R8_cls (q : ℚ) (hq : q ≠ 0) : Units.modPow ℚ 2 :=
  QuotientGroup.mk (Units.mk0 q hq)

/-- The class of a nonzero rational number is trivial iff the number is a square. -/
lemma cm8R8_cls_eq_one_iff {q : ℚ} (hq : q ≠ 0) : cm8R8_cls q hq = 1 ↔ IsSquare q :=
  Units.modPow.mk_eq_one_iff_isSquare

/-- The class of a product is the product of the classes. -/
lemma cm8R8_cls_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8R8_cls a ha * cm8R8_cls b hb = cm8R8_cls (a * b) (mul_ne_zero ha hb) := by
  rw [cm8R8_cls, cm8R8_cls, cm8R8_cls, ← QuotientGroup.mk_mul, Units.mk0_mul]

/-- Two nonzero rationals have the same class modulo squares iff their product is a square. -/
lemma cm8R8_cls_eq_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cm8R8_cls a ha = cm8R8_cls b hb ↔ IsSquare (a * b) := by
  have hinv : (cm8R8_cls b hb)⁻¹ = cm8R8_cls b hb :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, Units.modPow.pow_eq_one])
  rw [← cm8R8_cls_eq_one_iff (mul_ne_zero ha hb), ← cm8R8_cls_mul ha hb, mul_eq_one_iff_eq_inv,
    hinv]

/-! ### A halving criterion for the curves `y² = x³ + b x` -/

/-- Halving criterion for a curve `y² = x³ + b x` over a field (`b` is the coefficient `a₄`): a
point `(x, y)` with `x = u²` is twice a point as soon as `u² = s² - b / (4 s²)` for some `s`, that
is `4 s² u² = 4 s⁴ - b`. The line `Y = l X + m` with `l = 2 s + u` and `m = -(ξ u)` is then
tangent to the curve at the point of abscissa `ξ = 2 s² + 2 s u` and meets it again at the point of
abscissa `x`. -/
lemma cm8R8_two_smul_of_param_general {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] [W.IsCharNeTwoNF] (h2 : W.a₂ = 0)
    (h6 : W.a₆ = 0) {x y : K} (h : W.Nonsingular x y) {u s : K} (hx : x = u ^ 2)
    (hs : 4 * s ^ 2 * u ^ 2 = 4 * s ^ 4 - W.a₄) :
    ∃ P : W.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  rw [WeierstrassCurve.Affine.exists_eq_two_smul_iff]
  refine ⟨2 * s ^ 2 + 2 * s * u, 2 * s + u, -((2 * s ^ 2 + 2 * s * u) * u), ?_⟩
  -- the three coefficient identities
  have c2 : (2 * s + u) ^ 2 - 2 * (2 * s ^ 2 + 2 * s * u) - x = 0 := by
    rw [hx]; ring
  have c1 : (2 * s ^ 2 + 2 * s * u) ^ 2 + 2 * (2 * s ^ 2 + 2 * s * u) * x - W.a₄ +
      2 * (2 * s + u) * (-((2 * s ^ 2 + 2 * s * u) * u)) = 0 := by
    rw [hx]; linear_combination (-1) * hs
  have c0 : (-((2 * s ^ 2 + 2 * s * u) * u)) ^ 2 - (2 * s ^ 2 + 2 * s * u) ^ 2 * x = 0 := by
    rw [hx]; ring
  have hf : W.f = Polynomial.X ^ 3 + Polynomial.C W.a₄ * Polynomial.X := by
    change Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
      Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆ = _
    rw [h2, h6, map_zero, zero_mul, add_zero, add_zero]
  -- the difference of the two sides of the polynomial identity, for arbitrary `ξ`, `l`, `m`
  have key : ∀ ξ l m : K,
      (Polynomial.X - Polynomial.C ξ) ^ 2 * (Polynomial.X - Polynomial.C x) -
        (W.f - (Polynomial.C l * Polynomial.X + Polynomial.C m) ^ 2) =
      Polynomial.C (l ^ 2 - 2 * ξ - x) * Polynomial.X ^ 2 +
        Polynomial.C (ξ ^ 2 + 2 * ξ * x - W.a₄ + 2 * l * m) * Polynomial.X +
        Polynomial.C (m ^ 2 - ξ ^ 2 * x) := by
    intro ξ l m
    rw [hf]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [← sub_eq_zero, key, c2, c1, c0]
  simp only [map_zero, zero_mul, add_zero]

/-! ### The equation of the curve -/

/-- The Weierstrass equation of `E8` in explicit form. -/
lemma cm8R8_equation_iff (x y : ℚ) : E8.Equation x y ↔ y ^ 2 = x ^ 3 - 8 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -8 * x + 0 ↔ y ^ 2 = x ^ 3 - 8 * x
  constructor <;> intro h <;> linear_combination h

/-- The `x`-coordinate of a rational point of `y² = x³ - 8x` other than `(0, 0)` is a square or
`-2` times a square. -/
theorem cm8R8_x_class {x y : ℚ} (h : E8.Equation x y) (hx : x ≠ 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (x = u ^ 2 ∨ x = -(2 * u ^ 2)) := by
  have he := (cm8R8_equation_iff x y).mp h
  have h1 : ∀ p : ℤ, Prime p → p ∣ 1 → p ∣ 2 := fun p hp hp1 ↦
    absurd (isUnit_of_dvd_one hp1) hp.not_isUnit
  have h8 : ∀ p : ℤ, Prime p → p ∣ -8 → p ∣ 2 := by
    intro p hp hp8
    have e : (-8 : ℤ) = -(2 ^ 3) := by norm_num
    rw [e, dvd_neg] at hp8
    exact hp.dvd_of_dvd_pow hp8
  obtain ⟨u, hu, hxu | hxu | hxu | hxu⟩ := cm8R8_rat_sq_class (α := 1) (β := -8) (z := y) h1 h8 hx
    (by rw [he]; push_cast; ring)
  · exact ⟨u, hu, Or.inl hxu⟩
  · -- `x = -u ^ 2`: then `(y / u) ^ 2 = 8 - u ^ 4`
    exfalso
    refine cm8R8_quartic_neg_one_eight u (y / u) ?_
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hu), he, hxu]
    ring
  · -- `x = 2 * u ^ 2`: then `(y / (2 * u)) ^ 2 = 2 * u ^ 4 - 4`
    exfalso
    refine cm8R8_quartic_two_neg_four u (y / (2 * u)) ?_
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hu)), he, hxu]
    ring
  · exact ⟨u, hu, Or.inr hxu⟩

/-- Halving criterion: a rational point of `y² = x³ - 8x` with `x = u²` is twice a rational point
as soon as `u² = s² + 2 / s²` for some rational `s`, that is `s² u² = s⁴ + 2`. -/
lemma cm8R8_two_smul_of_param {x y : ℚ} (h : E8.Nonsingular x y) {u s : ℚ}
    (hx : x = u ^ 2) (hs : s ^ 2 * u ^ 2 = s ^ 4 + 2) :
    ∃ P : E8.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  haveI := cm8R8_isCharNeTwoNF
  haveI := isElliptic_E8
  refine cm8R8_two_smul_of_param_general (W := E8) (s := s) rfl rfl h hx ?_
  change 4 * s ^ 2 * u ^ 2 = 4 * s ^ 4 - -8
  linear_combination 4 * hs

/-- A rational point of `y² = x³ - 8x` whose `x`-coordinate is a nonzero square is twice a
rational point. -/
theorem cm8R8_exists_two_smul {x y : ℚ} (h : E8.Nonsingular x y) (u : ℚ) (hu : u ≠ 0)
    (hx : x = u ^ 2) :
    ∃ P : E8.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • P := by
  have he := (cm8R8_equation_iff x y).mp h.1
  rw [hx] at he
  -- `w = y / u` satisfies `w² = u⁴ - 8`
  obtain ⟨w, hw⟩ : ∃ w : ℚ, y = w * u := ⟨y / u, (div_mul_cancel₀ y hu).symm⟩
  have hw2 : w ^ 2 = u ^ 4 - 8 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hu) ?_
    rw [hw] at he
    linear_combination he
  -- `t = w + u²` satisfies `t + 8 / t = 2 u²`
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = w + u ^ 2 := ⟨_, rfl⟩
  have h2 : 2 * t * u ^ 2 = t ^ 2 + 8 := by
    rw [ht]
    linear_combination -hw2
  have hu2 : 0 < u ^ 2 := by positivity
  have ht0 : 0 < t := by
    by_contra hneg
    have ht' : t ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr ht') hu2.le, sq_nonneg t]
  -- `t (2 t² + 16) = (2 t u)²`, hence `t` is a square or twice a square
  have h16 : ∀ p : ℤ, Prime p → p ∣ 16 → p ∣ 2 := by
    intro p hp hp16
    have e : (16 : ℤ) = 2 ^ 4 := by norm_num
    rw [e] at hp16
    exact hp.dvd_of_dvd_pow hp16
  obtain ⟨s, hs0, hs⟩ := cm8R8_rat_sq_class (α := 2) (β := 16) (x := t) (z := 2 * t * u)
    (fun p _ hp2 ↦ hp2) h16 ht0.ne' (by push_cast; linear_combination (2 * t) * h2)
  have hs2 : 0 < s ^ 2 := by positivity
  rcases hs with hs | hs | hs | hs
  · -- `t = s²`: the parameter is `2 / s`
    obtain ⟨r, hrs⟩ : ∃ r : ℚ, r * s = 1 := ⟨s⁻¹, inv_mul_cancel₀ hs0⟩
    refine cm8R8_two_smul_of_param h (s := 2 * r) hx ?_
    rw [hs] at h2
    linear_combination (2 * r ^ 4) * h2 +
      (2 * (1 + r * s) * (1 + r ^ 2 * s ^ 2) - 4 * r ^ 2 * u ^ 2 * (1 + r * s)) * hrs
  · exfalso
    rw [hs] at ht0
    linarith
  · -- `t = 2 s²`: the parameter is `s`
    refine cm8R8_two_smul_of_param h (s := s) hx ?_
    rw [hs] at h2
    linear_combination (1 / 4 : ℚ) * h2
  · exfalso
    rw [hs] at ht0
    linarith

/-! ### The 2-descent -/

section cm8R8_descent

attribute [local instance] isElliptic_E8 cm8R8_isCharNeTwoNF

/-- The cubic `f = X ^ 3 - 8 X` of `E8`, evaluated at a rational number. -/
lemma cm8R8_eval_f (x : ℚ) : E8.f.eval x = x ^ 3 - 8 * x := by
  rw [WeierstrassCurve.Affine.eval_f]
  change x ^ 3 + 0 * x ^ 2 + -8 * x + 0 = x ^ 3 - 8 * x
  ring

/-- `8` is not the square of a rational number. -/
lemma cm8R8_sq_ne_eight (w : ℚ) : w ^ 2 ≠ 8 := by
  intro h
  have h2 : IsSquare (8 : ℚ) := ⟨w, by rw [← h, sq]⟩
  exact absurd h2 (by norm_num)

/-- The only rational root of `f = X ^ 3 - 8 X` is `0`. -/
lemma cm8R8_eval_f_eq_zero_iff (x : ℚ) : E8.f.eval x = 0 ↔ x = 0 := by
  rw [cm8R8_eval_f]
  constructor
  · intro h
    have h' : x * (x ^ 2 - 8) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0) (cm8R8_sq_ne_eight x)
  · rintro rfl
    norm_num

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm8R8_nonsingular_T : E8.Nonsingular 0 0 :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((cm8R8_equation_iff 0 0).mpr (by norm_num))

/-! ### The descent homomorphism -/

/-- Evaluation at the rational root `0` of `f = X ^ 3 - 8 X`, as a ring homomorphism from
`ℚ[X] / (f)` to `ℚ`. -/
noncomputable def cm8R8_ev : E8.A →+* ℚ :=
  AdjoinRoot.lift (RingHom.id ℚ) 0 (by rw [Polynomial.eval₂_id, cm8R8_eval_f]; norm_num)

/-- The homomorphism `cm8R8_ev` maps the class of a polynomial to its value at `0`. -/
lemma cm8R8_ev_mk (p : Polynomial ℚ) : cm8R8_ev (AdjoinRoot.mk E8.f p) = p.eval 0 := by
  rw [cm8R8_ev, AdjoinRoot.lift_mk, Polynomial.eval₂_id]

/-- The first component of the 2-descent homomorphism: a point `(x, y)` with `x ≠ 0` goes to the
class of `x` modulo squares, and `(0, 0)` goes to the class of `-8`. -/
noncomputable def cm8R8_alpha : Multiplicative E8.Point →* Units.modPow ℚ 2 :=
  (Units.modPow.map (cm8R8_ev : E8.A →* ℚ) 2).comp WeierstrassCurve.Affine.μ

/-- The value of `cm8R8_alpha` at a point `(x, y)` with `x ≠ 0` is the class of `x`. -/
lemma cm8R8_alpha_some_of_ne {x y : ℚ} (h : E8.Nonsingular x y) (hx : x ≠ 0) :
    cm8R8_alpha (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h)) =
      cm8R8_cls x hx := by
  have hf : E8.f.eval x ≠ 0 := fun h0 ↦ hx ((cm8R8_eval_f_eq_zero_iff x).mp h0)
  rw [cm8R8_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8R8_ev (AdjoinRoot.mk E8.f (Polynomial.C x - Polynomial.X)) = x
  rw [cm8R8_ev_mk, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero]

/-- The value of `cm8R8_alpha` at the point `T = (0, 0)` is the class of `-8`. -/
lemma cm8R8_alpha_some_zero {y : ℚ} (h : E8.Nonsingular 0 y) :
    cm8R8_alpha (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some 0 y h)) =
      cm8R8_cls (-8) (by norm_num) := by
  have hf : E8.f.eval 0 = 0 := (cm8R8_eval_f_eq_zero_iff 0).mpr rfl
  rw [cm8R8_alpha, MonoidHom.comp_apply, WeierstrassCurve.Affine.μ_apply,
    WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hf,
    Units.modPow.map_unit]
  refine congrArg _ (Units.ext ?_)
  change cm8R8_ev (AdjoinRoot.mk E8.f (Polynomial.C 0 - Polynomial.X + E8.fCofactor 0)) = -8
  rw [cm8R8_ev_mk, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    WeierstrassCurve.Affine.eval_fCofactor_self]
  change (0 : ℚ) - 0 + (3 * 0 ^ 2 + 2 * 0 * 0 + -8) = -8
  norm_num

/-- The kernel of `cm8R8_alpha` is the subgroup of doubles. -/
lemma cm8R8_alpha_eq_one_iff (P : E8.Point) :
    cm8R8_alpha (Multiplicative.ofAdd P) = 1 ↔ ∃ Q : E8.Point, P = 2 • Q := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, (nsmul_zero 2).symm⟩
    · by_cases hx : x = 0
      · subst hx
        rw [cm8R8_alpha_some_zero, cm8R8_cls_eq_one_iff] at hP
        exact absurd hP (by norm_num)
      · rw [cm8R8_alpha_some_of_ne h hx, cm8R8_cls_eq_one_iff] at hP
        obtain ⟨r, hr⟩ := hP
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact hx (by rw [hr, mul_zero])
        exact cm8R8_exists_two_smul h r hr0 (by rw [hr, sq])
  · rintro ⟨Q, rfl⟩
    rw [ofAdd_nsmul, map_pow, Units.modPow.pow_eq_one]

/-- The values of `cm8R8_alpha` are among the classes of `1` and `-2`. -/
lemma cm8R8_alpha_mem (P : E8.Point) :
    cm8R8_alpha (Multiplicative.ofAdd P) ∈
      ({cm8R8_cls 1 one_ne_zero, cm8R8_cls (-2) (by norm_num)} : Set (Units.modPow ℚ 2)) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases P with _ | ⟨x, y, h⟩
  · left
    rw [show Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.zero : E8.Point) = 1 from rfl,
      map_one, eq_comm, cm8R8_cls_eq_one_iff]
    exact ⟨1, by norm_num⟩
  · by_cases hx : x = 0
    · subst hx
      right
      rw [cm8R8_alpha_some_zero h, cm8R8_cls_eq_iff]
      exact ⟨4, by norm_num⟩
    · rw [cm8R8_alpha_some_of_ne h hx]
      obtain ⟨u, -, hxu | hxu⟩ := cm8R8_x_class h.1 hx
      · left
        rw [cm8R8_cls_eq_iff]
        exact ⟨u, by rw [hxu]; ring⟩
      · right
        rw [cm8R8_cls_eq_iff]
        exact ⟨2 * u, by rw [hxu]; ring⟩

/-- The image of `cm8R8_alpha` has at most two elements. -/
lemma cm8R8_card_range_le : Nat.card cm8R8_alpha.range ≤ 2 := by
  have h : Nat.card cm8R8_alpha.range =
      (cm8R8_alpha.range : Set (Units.modPow ℚ 2)).ncard := rfl
  have hsub : (cm8R8_alpha.range : Set (Units.modPow ℚ 2)) ⊆
      {cm8R8_cls 1 one_ne_zero, cm8R8_cls (-2) (by norm_num)} := by
    rintro _ ⟨P', rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    exact cm8R8_alpha_mem P
  rw [h]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  rw [Set.ncard_singleton]

/-- The subgroup of doubles has index at most `2` in the group of rational points of `E8`. -/
lemma cm8R8_index_le : (nsmulAddMonoidHom (α := E8.Point) 2).range.index ≤ 2 := by
  have hker : cm8R8_alpha.ker = (nsmulAddMonoidHom (α := E8.Point) 2).range.toSubgroup := by
    ext P'
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    rw [MonoidHom.mem_ker, cm8R8_alpha_eq_one_iff, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
      AddMonoidHom.mem_range]
    simp only [nsmulAddMonoidHom_apply]
    exact exists_congr fun Q ↦ eq_comm
  rw [← AddSubgroup.index_toSubgroup, ← hker, Subgroup.index_ker]
  exact cm8R8_card_range_le

/-- A rational point of `E8` is killed by `2` iff it is `0` or `T = (0, 0)`. -/
lemma cm8R8_two_nsmul_eq_zero_iff (P : E8.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = WeierstrassCurve.Affine.Point.some 0 0 cm8R8_nonsingular_T := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
  · rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rintro ⟨-, hy⟩
      have hy0 : y = 0 := by
        rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF] at hy
        linarith
      subst hy0
      have hx : x = 0 := by
        have he := (cm8R8_equation_iff x 0).mp h.1
        apply (cm8R8_eval_f_eq_zero_iff x).mp
        rw [cm8R8_eval_f]
        linear_combination -he
      subst hx
      exact Or.inr rfl
    · rintro (h0 | h0)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
      · rw [WeierstrassCurve.Affine.Point.some.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact ⟨rfl, by rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]; norm_num⟩

/-- The rational points of `E8` killed by `2` are `0` and `T = (0, 0)`. -/
lemma cm8R8_card_ker : Nat.card (nsmulAddMonoidHom (α := E8.Point) 2).ker = 2 := by
  have hset : ((nsmulAddMonoidHom (α := E8.Point) 2).ker : Set E8.Point) =
      {0, WeierstrassCurve.Affine.Point.some 0 0 cm8R8_nonsingular_T} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
      cm8R8_two_nsmul_eq_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := E8.Point) 2).ker =
      ((nsmulAddMonoidHom (α := E8.Point) 2).ker : Set E8.Point).ncard := rfl
  rw [h, hset, Set.ncard_pair (WeierstrassCurve.Affine.Point.some_ne_zero _).symm]

end cm8R8_descent

/-- The group of rational points of `E8` has rank zero: by the Mordell-Weil theorem the index of
the subgroup of doubles, which is at most `2`, is `2 ^ rank` times the number `2` of points killed
by `2`. -/
theorem finrank_point_E8 : Module.finrank ℤ E8.Point = 0 := by
  haveI := isElliptic_E8
  haveI : IsAddFG E8.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  refine cm8R8_finrank_eq_zero_of_index_le E8.Point ?_ ?_
  · rw [cm8R8_card_ker]
    exact two_ne_zero
  · rw [cm8R8_card_ker]
    exact cm8R8_index_le

end OMACM8

end cm8R8_piece

section cm8Rn8_piece

namespace OMACM8

/-! Package cm8Rn8: the group of rational points of the curve `y² = x³ + 8x` has rank 1.

The two results of this file are

* `OMACM8.isElliptic_En8`: the curve is elliptic, its discriminant being `-32768 = -2 ^ 15`;
* `OMACM8.finrank_point_En8`: its group `Γ` of rational points has rank one.

The proof of the second statement is a complete 2-descent with the homomorphism `μ` of the
library, whose kernel is `2 Γ`. Let `T = (0, 0)` and `G = (1, 3)`, and let `θ` be the class of `X`
in `ℚ[X] / (X ^ 2 + 8)`, so that `θ ^ 2 = -8`.

* Rank formula (`cm8Rn8_card_range_mu`): by the Mordell-Weil theorem, the number of elements of
  the image of `μ` is `2 ^ rank` times the number of elements of `Γ[2]`. Here `Γ[2] = {0, T}`
  (`cm8Rn8_card_ker`), so the claim is that the image of `μ` has `4` elements.
* Components (`cm8Rn8_pi1`, `cm8Rn8_pi2`, `cm8Rn8_mu_eq_one`): the Chinese remainder isomorphism
  `ℚ[X] / (X ^ 3 + 8 X) ≃ ℚ × ℚ[X] / (X ^ 2 + 8)` turns `μ` into a pair of homomorphisms, and
  `μ(P) = 1` as soon as both components of `P` are trivial. The first component of `(x, y)` with
  `x ≠ 0` is the class of `x` modulo rational squares, that of `T` is the class of `8`; the second
  component of `(x, y)` with `x ≠ 0` is the class of `x - θ`.
* The first component takes at most the two values `1` and the class of `2` (`cm8Rn8_alpha_mem`):
  if `y² = x (x² + 8)` and `x ≠ 0`, then `x > 0` and `x` is a square or twice a square
  (`cm8Rn8_x_class`).
* Key identity (`cm8Rn8_key`, `cm8Rn8_exists_param`): if `x = u²` and `t = y / u + x`, then
  `2 t x = t² - 8` and `2 t (x - θ) = (t - θ)²`, so the second component of `(x, y)` is the class of
  the rational number `2 t`. Moreover `2 t ((2 t)² - 32) = (4 t u)²`, so one of `2 t`, `-2 t`,
  `4 t`, `-4 t` is a rational square. A rational number `q` is a square in `ℚ[X] / (X ^ 2 + 8)` iff
  `q` or `-8 q` is a rational square (`cm8Rn8_isSquare_of_En8_iff`). Hence `2 t` or `16 t` is a
  square in `ℚ[X] / (X ^ 2 + 8)` (`cm8Rn8_isSquare_of_or`), and `16 t` is the product of `2 t` with
  the value `8` of `2 t` at the point `G`: on the kernel of the first component, `μ` takes at most
  the two values `1` and `μ(G)` (`cm8Rn8_mu_of_alpha_eq_one`).
* Hence the image of `μ` is `{1, μ(T), μ(G), μ(T) μ(G)}` (`cm8Rn8_mu_mem`). These four elements
  are distinct (`cm8Rn8_card_range`): the first components of `T` and `G` differ because `8` is
  not a rational square, and the second component of `G` is not trivial because `8` is not a
  square in `ℚ[X] / (X ^ 2 + 8)`, neither `8` nor `-64` being a rational square.

The statements up to and including the section `cm8Rn8_quadratic` do not depend on the curve
`En8`:

* the descent step on rational numbers: `cm8Rn8_rat_sq_class`;
* classes of units modulo squares: `cm8Rn8_cls`, `cm8Rn8_cls_eq_one_iff`, `cm8Rn8_cls_eq_iff`,
  `cm8Rn8_cls_mul`, `cm8Rn8_map_cls`, and the count `cm8Rn8_ncard_four`;
* the rank formula over a number field: `cm8Rn8_card_range_mu`;
* for a curve `y ^ 2 = cubic` over a field and a root `x₀` of the cubic in this field, the two
  components of `μ`: `cm8Rn8_ev`, `cm8Rn8_pr`, `cm8Rn8_pi1`, `cm8Rn8_pi2`, `cm8Rn8_mu_eq_one`,
  their values `cm8Rn8_mu_some`, `cm8Rn8_mu_root`, `cm8Rn8_pi1_some`, `cm8Rn8_pi1_root`,
  `cm8Rn8_pi2_some`, and the points killed by `2` when `x₀` is the only root:
  `cm8Rn8_card_ker_two`;
* for a curve `y² = x³ + b x` over a field, the quadratic algebra `K[X] / (X ^ 2 + b)`:
  `cm8Rn8_of`, `cm8Rn8_theta`, `cm8Rn8_theta_sq`, `cm8Rn8_isSquare_of_iff`, `cm8Rn8_key`,
  `cm8Rn8_pi2_of_param`, `cm8Rn8_exists_param`.
-/

-- The elliptic curve `y² = x³ + 8x` over the rationals.

/-- The discriminant of `En8` is `-32768 = -2 ^ 15`. -/
lemma cm8Rn8_discr : En8.Δ = -32768 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The curve `En8` is elliptic: its discriminant `-32768` is a unit of the rationals. -/
theorem isElliptic_En8 : En8.IsElliptic :=
  ⟨by rw [cm8Rn8_discr]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-! ### A descent step on rational numbers

If `x * (α * x ^ 2 + β)` is a rational square, where the integers `α` and `β` have no odd prime
factor, then one of `x`, `-x`, `2 * x`, `-2 * x` is a rational square (`cm8Rn8_rat_sq_class`).
Write `x = a / b` in lowest terms: `a * b * (α * a ^ 2 + β * b ^ 2)` is an integer square and the
only prime that can divide both `a * b` and `α * a ^ 2 + β * b ^ 2` is `2`. (This is the argument
of the package `cm2Aa` for the curve `y² = x³ - 2x`, with the conclusion stated with `IsSquare`.)
-/

/-- A rational number whose square is an integer is an integer. -/
lemma cm8Rn8_rat_eq_int_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) :
    ∃ c : ℤ, q = (c : ℚ) := by
  have hden : q.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have hq : q.den = 1 := (pow_eq_one_iff_left two_ne_zero).mp hden
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hq).symm⟩

/-- If `m * n` is a square of integers and `2` is the only prime that can divide both `m` and `n`,
then one of `m`, `-m`, `2 * m`, `-2 * m` is a square. -/
lemma cm8Rn8_int_sq_class {m n c : ℤ} (h : m * n = c ^ 2)
    (hp : ∀ p : ℤ, Prime p → p ∣ m → p ∣ n → p ∣ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2) ∧ IsSquare (ε * m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨1, Or.inl rfl, 0, by ring⟩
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
  -- hence `m'` is a square up to sign, and the parity of `i` decides between the four cases
  obtain ⟨s, hs⟩ := Int.sq_of_isCoprime hcop heq
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
  · rcases hs with hs | hs
    · exact ⟨1, Or.inl rfl, 2 ^ k * s, by rw [hm', hk, hs]; ring⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), 2 ^ k * s, by rw [hm', hk, hs]; ring⟩
  · rcases hs with hs | hs
    · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), 2 ^ (k + 1) * s, by rw [hm', hk, hs]; ring⟩
    · exact ⟨-2, Or.inr (Or.inr (Or.inr rfl)), 2 ^ (k + 1) * s, by rw [hm', hk, hs]; ring⟩

/-- Integer form of the descent step: if `a` and `b` are coprime, `a * b * (α * a ^ 2 + β * b ^ 2)`
is a square and the coefficients `α`, `β` divide powers of `2`, then one of `a * b`, `-a * b`,
`2 * a * b`, `-2 * a * b` is a square. -/
lemma cm8Rn8_int_class_of_coprime {α β a b c : ℤ} {k l : ℕ} (hα : α ∣ 2 ^ k) (hβ : β ∣ 2 ^ l)
    (hab : IsCoprime a b) (h : a * b * (α * a ^ 2 + β * b ^ 2) = c ^ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2) ∧ IsSquare (ε * (a * b)) := by
  refine cm8Rn8_int_sq_class h fun p hp hpm hpn ↦ ?_
  rcases hp.dvd_or_dvd hpm with ha | hb
  · have h1 : p ∣ β * b ^ 2 :=
      (dvd_add_right (Dvd.dvd.mul_left (dvd_pow ha two_ne_zero) α)).mp hpn
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact hp.dvd_of_dvd_pow (h2.trans hβ)
    · exact absurd (hab.isUnit_of_dvd' ha (hp.dvd_of_dvd_pow h2)) hp.not_isUnit
  · have h1 : p ∣ α * a ^ 2 :=
      (dvd_add_left (Dvd.dvd.mul_left (dvd_pow hb two_ne_zero) β)).mp hpn
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact hp.dvd_of_dvd_pow (h2.trans hα)
    · exact absurd (hab.isUnit_of_dvd' (hp.dvd_of_dvd_pow h2) hb) hp.not_isUnit

/-- Rational form of the descent step: if `x * (α * x ^ 2 + β)` is a rational square and the
integers `α`, `β` divide powers of `2`, then one of `x`, `-x`, `2 * x`, `-2 * x` is a rational
square. -/
lemma cm8Rn8_rat_sq_class {α β : ℤ} {k l : ℕ} (hα : α ∣ 2 ^ k) (hβ : β ∣ 2 ^ l) {x z : ℚ}
    (h : z ^ 2 = x * (α * x ^ 2 + β)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2) ∧ IsSquare (ε * x) := by
  have hb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  -- clear denominators: with `x = a / b` in lowest terms, `a * b * (α * a ^ 2 + β * b ^ 2)` is the
  -- square of the rational number `z * b ^ 2`, which is therefore an integer
  have key : (z * (x.den : ℚ) ^ 2) ^ 2 =
      ((x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num x]
    linear_combination ((x.den : ℚ) ^ 4) * h
  obtain ⟨c, hc⟩ := cm8Rn8_rat_eq_int_of_sq_eq_int key
  rw [hc] at key
  have keyZ : x.num * (x.den : ℤ) * (α * x.num ^ 2 + β * (x.den : ℤ) ^ 2) = c ^ 2 := by
    exact_mod_cast key.symm
  obtain ⟨ε, hε, r, hr⟩ := cm8Rn8_int_class_of_coprime hα hβ x.isCoprime_num_den keyZ
  -- `ε * x = ε * a * b / b ^ 2` is the square of `r / b`
  refine ⟨(ε : ℚ), ?_, (r : ℚ) / x.den, ?_⟩
  · rcases hε with rfl | rfl | rfl | rfl
    · exact Or.inl (by norm_cast)
    · exact Or.inr (Or.inl (by norm_cast))
    · exact Or.inr (Or.inr (Or.inl (by norm_cast)))
    · exact Or.inr (Or.inr (Or.inr (by norm_cast)))
  · have hr' : (ε : ℚ) * ((x.num : ℚ) * (x.den : ℚ)) = (r : ℚ) * r := by exact_mod_cast hr
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb hb)]
    linear_combination ((ε : ℚ) * x.den) * (Rat.mul_den_eq_num x) + hr'

/-! ### Classes of units modulo squares -/

/-- The class of a unit of a commutative monoid in the group of units modulo squares. -/
noncomputable def cm8Rn8_cls {α : Type*} [CommMonoid α] (a : α) (ha : IsUnit a) :
    Units.modPow α 2 :=
  QuotientGroup.mk ha.unit

/-- The class of a unit is trivial iff the unit is a square. -/
lemma cm8Rn8_cls_eq_one_iff {α : Type*} [CommMonoid α] {a : α} (ha : IsUnit a) :
    cm8Rn8_cls a ha = 1 ↔ IsSquare a := by
  rw [cm8Rn8_cls, Units.modPow.mk_eq_one_iff_isSquare, IsUnit.unit_spec]

/-- The class of a product of units is the product of the classes. -/
lemma cm8Rn8_cls_mul {α : Type*} [CommMonoid α] {a b : α} (ha : IsUnit a) (hb : IsUnit b) :
    cm8Rn8_cls a ha * cm8Rn8_cls b hb = cm8Rn8_cls (a * b) (ha.mul hb) := by
  change (QuotientGroup.mk ha.unit * QuotientGroup.mk hb.unit : Units.modPow α 2) =
    QuotientGroup.mk (ha.mul hb).unit
  rw [IsUnit.unit_mul]
  rfl

/-- Every element of the group of units modulo squares is killed by `2`. -/
lemma cm8Rn8_modPow_mul_self {α : Type*} [CommMonoid α] (m : Units.modPow α 2) : m * m = 1 := by
  rw [← sq, Units.modPow.pow_eq_one]

/-- Two units have the same class modulo squares iff their product is a square. -/
lemma cm8Rn8_cls_eq_iff {α : Type*} [CommMonoid α] {a b : α} (ha : IsUnit a) (hb : IsUnit b) :
    cm8Rn8_cls a ha = cm8Rn8_cls b hb ↔ IsSquare (a * b) := by
  rw [← cm8Rn8_cls_eq_one_iff (ha.mul hb), ← cm8Rn8_cls_mul ha hb, mul_eq_one_iff_eq_inv,
    inv_eq_of_mul_eq_one_right (cm8Rn8_modPow_mul_self _)]

/-- The image of the class of a unit `a` under the map induced by a homomorphism `φ` is the class
of `φ a`. -/
lemma cm8Rn8_map_cls {α β : Type*} [CommMonoid α] [CommMonoid β] (φ : α →* β) {a : α}
    (ha : IsUnit a) {b : β} (hb : φ a = b) (hu : IsUnit b) :
    Units.modPow.map φ 2 (cm8Rn8_cls a ha) = cm8Rn8_cls b hu := by
  subst hb
  exact Units.modPow.map_unit φ 2 ha

/-- In a group, if `a`, `b` are distinct and nontrivial and `b` is killed by `2`, then the four
elements `1`, `a`, `b`, `a * b` are distinct. -/
lemma cm8Rn8_ncard_four {G : Type*} [Group G] {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (hb2 : b * b = 1) : ({1, a, b, a * b} : Set G).ncard = 4 := by
  have h3 : b ≠ a * b := fun h ↦ ha (mul_eq_right.mp h.symm)
  have h2 : a ∉ ({b, a * b} : Set G) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hab, fun h ↦ hb (mul_eq_left.mp h.symm)⟩
  have h1 : (1 : G) ∉ ({a, b, a * b} : Set G) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ha h.symm, fun h ↦ hb h.symm, fun h ↦ hab ?_⟩
    rw [mul_eq_one_iff_eq_inv.mp h.symm, inv_eq_of_mul_eq_one_right hb2]
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_pair h3]

/-! ### The rank formula of the 2-descent -/

/-- The rank formula of the 2-descent over a number field: for an elliptic curve `y ^ 2 = cubic`,
the number of elements of the image of the descent homomorphism `μ` is `2 ^ rank` times the number
of points killed by `2`. -/
lemma cm8Rn8_card_range_mu {F : Type*} [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] [W.IsCharNeTwoNF] :
    Nat.card (WeierstrassCurve.Affine.μ (W := W)).range =
      2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  haveI : IsAddFG W.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  rw [← AddSubgroup.index_range_nsmul_of_fg W.Point two_ne_zero, ← Subgroup.index_ker,
    WeierstrassCurve.Affine.ker_μ_eq, AddSubgroup.index_toSubgroup]

/-! ### The two components of the descent homomorphism at a rational root -/

section cm8Rn8_components

open WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} [W.IsElliptic] [W.IsCharNeTwoNF]
  {x₀ : K} (hx₀ : W.f.eval x₀ = 0)

/-- Evaluation at a root `x₀` of `f` in the base field, as a ring homomorphism
`K[X] / (f) → K`. -/
noncomputable def cm8Rn8_ev : W.A →+* K :=
  (RingHom.fst K (W.A' x₀)).comp (W.equivProdA' hx₀).toRingHom

/-- The projection `K[X] / (f) → K[X] / (g)`, where `f = g * (X - x₀)`. -/
noncomputable def cm8Rn8_pr : W.A →+* W.A' x₀ :=
  (RingHom.snd K (W.A' x₀)).comp (W.equivProdA' hx₀).toRingHom

/-- `cm8Rn8_ev` maps the class of a polynomial `p` to `p(x₀)`. -/
lemma cm8Rn8_ev_mk (p : K[X]) : cm8Rn8_ev hx₀ (AdjoinRoot.mk W.f p) = p.eval x₀ := rfl

/-- `cm8Rn8_pr` maps the class of a polynomial `p` modulo `f` to its class modulo `g`. -/
lemma cm8Rn8_pr_mk (p : K[X]) :
    cm8Rn8_pr hx₀ (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W.fCofactor x₀) p := rfl

/-- A class of `K[X] / (f)` modulo squares is trivial as soon as its two components are: a unit of
a product of two rings is a square iff both of its components are squares. -/
lemma cm8Rn8_eq_one_of_map_eq_one (m : W.M)
    (h1 : Units.modPow.map (cm8Rn8_ev hx₀ : W.A →* K) 2 m = 1)
    (h2 : Units.modPow.map (cm8Rn8_pr hx₀ : W.A →* W.A' x₀) 2 m = 1) : m = 1 := by
  induction m using QuotientGroup.induction_on with
  | H u =>
    rw [Units.modPow.map_mk, Units.modPow.mk_eq_one_iff_isSquare] at h1 h2
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    rw [Units.modPow.mk_eq_one_iff_isSquare]
    have hsq : IsSquare (W.equivProdA' hx₀ (u : W.A)) := ⟨(r, s), Prod.ext hr hs⟩
    have h3 := hsq.map (W.equivProdA' hx₀).symm
    rwa [RingEquiv.symm_apply_apply] at h3

variable [DecidableEq K]

/-- The first component of the 2-descent homomorphism at the root `x₀`, with values in the
nonzero elements of the base field modulo squares. -/
noncomputable def cm8Rn8_pi1 : Multiplicative W.Point →* Units.modPow K 2 :=
  (Units.modPow.map (cm8Rn8_ev hx₀ : W.A →* K) 2).comp μ

/-- The second component of the 2-descent homomorphism at the root `x₀`, with values in the units
of `K[X] / (g)` modulo squares, where `f = g * (X - x₀)`. -/
noncomputable def cm8Rn8_pi2 : Multiplicative W.Point →* Units.modPow (W.A' x₀) 2 :=
  (Units.modPow.map (cm8Rn8_pr hx₀ : W.A →* W.A' x₀) 2).comp μ

/-- A point is in the kernel of `μ` as soon as it is in the kernels of both components. -/
lemma cm8Rn8_mu_eq_one {P : Multiplicative W.Point} (h1 : cm8Rn8_pi1 hx₀ P = 1)
    (h2 : cm8Rn8_pi2 hx₀ P = 1) : μ P = 1 :=
  cm8Rn8_eq_one_of_map_eq_one hx₀ _ h1 h2

/-- The value of `μ` at a point `(x, y)` with `f(x) ≠ 0` is the class of `x - X`. -/
lemma cm8Rn8_mu_some {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x ≠ 0) :
    μ (Multiplicative.ofAdd (Point.some x y h)) =
      cm8Rn8_cls (AdjoinRoot.mk W.f (C x - X)) (isUnit_mk_sub_X_of_eval_f_ne_zero hf) := by
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hf]
  rfl

/-- The value of `μ` at a point `(x, y)` with `f(x) = 0` is the class of `x - X + f / (X - x)`. -/
lemma cm8Rn8_mu_root {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x = 0) :
    μ (Multiplicative.ofAdd (Point.some x y h)) =
      cm8Rn8_cls (AdjoinRoot.mk W.f (C x - X + W.fCofactor x))
        (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hf) := by
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hf]
  rfl

/-- The first component of a point `(x, y)` with `f(x) ≠ 0` is the class of `x - x₀`. -/
lemma cm8Rn8_pi1_some {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x ≠ 0) {c : K}
    (hc : x - x₀ = c) (hu : IsUnit c) :
    cm8Rn8_pi1 hx₀ (Multiplicative.ofAdd (Point.some x y h)) = cm8Rn8_cls c hu := by
  rw [cm8Rn8_pi1, MonoidHom.comp_apply, cm8Rn8_mu_some h hf]
  refine cm8Rn8_map_cls _ _ ?_ hu
  change cm8Rn8_ev hx₀ (AdjoinRoot.mk W.f (C x - X)) = c
  rw [cm8Rn8_ev_mk, eval_sub, eval_C, eval_X, hc]

/-- The first component of the point `(x₀, 0)` is the class of `f'(x₀)`. -/
lemma cm8Rn8_pi1_root {y : K} (h : W.Nonsingular x₀ y) {c : K}
    (hc : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ = c) (hu : IsUnit c) :
    cm8Rn8_pi1 hx₀ (Multiplicative.ofAdd (Point.some x₀ y h)) = cm8Rn8_cls c hu := by
  rw [cm8Rn8_pi1, MonoidHom.comp_apply, cm8Rn8_mu_root h hx₀]
  refine cm8Rn8_map_cls _ _ ?_ hu
  change cm8Rn8_ev hx₀ (AdjoinRoot.mk W.f (C x₀ - X + W.fCofactor x₀)) = c
  rw [cm8Rn8_ev_mk, eval_add, eval_sub, eval_C, eval_X, eval_fCofactor_self, sub_self, zero_add,
    hc]

/-- The second component of a point `(x, y)` with `f(x) ≠ 0` is the class of `x - X` in
`K[X] / (g)`. -/
lemma cm8Rn8_pi2_some {x y : K} (h : W.Nonsingular x y) (hf : W.f.eval x ≠ 0) {c : W.A' x₀}
    (hc : AdjoinRoot.mk (W.fCofactor x₀) (C x - X) = c) :
    ∃ hu : IsUnit c,
      cm8Rn8_pi2 hx₀ (Multiplicative.ofAdd (Point.some x y h)) = cm8Rn8_cls c hu := by
  have hb : (cm8Rn8_pr hx₀ : W.A →* W.A' x₀) (AdjoinRoot.mk W.f (C x - X)) = c := hc
  have hu : IsUnit c := by
    rw [← hb]
    exact (isUnit_mk_sub_X_of_eval_f_ne_zero hf).map _
  refine ⟨hu, ?_⟩
  rw [cm8Rn8_pi2, MonoidHom.comp_apply, cm8Rn8_mu_some h hf]
  exact cm8Rn8_map_cls _ _ hb hu

/-- If `x₀` is the only root of `f` in the base field, then exactly two points are killed by `2`:
the points `0` and `(x₀, 0)`. -/
lemma cm8Rn8_card_ker_two (hroot : ∀ x : K, W.f.eval x = 0 ↔ x = x₀) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2 := by
  have hT : W.Nonsingular x₀ 0 := nonsingular_of_eval_f_eq_zero ((hroot x₀).mpr rfl)
  have key : ∀ P : W.Point, 2 • P = 0 ↔ P = 0 ∨ P = Point.some x₀ 0 hT := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ nsmul_zero 2⟩
    · rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
      constructor
      · rintro ⟨-, hy⟩
        rw [negY_of_isCharNeTwoNF] at hy
        have h2y : 2 * y = 0 := by linear_combination hy
        obtain rfl : y = 0 := (mul_eq_zero.mp h2y).resolve_left W.two_ne_zero
        obtain rfl : x = x₀ := (hroot x).mp
          (((equation_iff_eval_f_eq_sq W x 0).mp h.1).trans (zero_pow two_ne_zero))
        exact Or.inr rfl
      · rintro (h0 | h0)
        · exact absurd h0 (Point.some_ne_zero h)
        · rw [Point.some.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          exact ⟨rfl, by rw [negY_of_isCharNeTwoNF, neg_zero]⟩
  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      {0, Point.some x₀ 0 hT} := by
    ext P
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, key, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  have h : Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard := rfl
  rw [h, hset, Set.ncard_pair (Point.some_ne_zero _).symm]

end cm8Rn8_components

/-! ### The quadratic algebra `K[X] / (X ^ 2 + b)` of a curve `y² = x³ + b x` -/

section cm8Rn8_quadratic

open WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The structure map from the base field `K` to the quadratic algebra `K[X] / (g)`, where
`f = g * X`. -/
noncomputable def cm8Rn8_of : K →+* W.A' 0 := AdjoinRoot.of (W.fCofactor 0)

/-- The class `θ` of `X` in the quadratic algebra `K[X] / (g)`, where `f = g * X`. -/
noncomputable def cm8Rn8_theta : W.A' 0 := AdjoinRoot.root (W.fCofactor 0)

/-- The class of `r X + s` in `K[X] / (g)` is `r θ + s`. -/
lemma cm8Rn8_mk_linear (r s : K) :
    AdjoinRoot.mk (W.fCofactor 0) (C r * X + C s) =
      cm8Rn8_of W r * cm8Rn8_theta W + cm8Rn8_of W s := by
  rw [map_add, map_mul]
  rfl

/-- The class of `x - X` in `K[X] / (g)` is `x - θ`. -/
lemma cm8Rn8_mk_sub (x : K) :
    AdjoinRoot.mk (W.fCofactor 0) (C x - X) = cm8Rn8_of W x - cm8Rn8_theta W := by
  rw [map_sub]
  rfl

variable {W} {b : K}

/-- For a curve `y² = x³ + b x`, the cofactor of `X` in `f = X ^ 3 + b X` is `X ^ 2 + b`. -/
lemma cm8Rn8_fCofactor_zero (h₂ : W.a₂ = 0) (h₄ : W.a₄ = b) : W.fCofactor 0 = X ^ 2 + C b := by
  change X ^ 2 + C (0 + W.a₂) * X + C (0 ^ 2 + W.a₂ * 0 + W.a₄) = X ^ 2 + C b
  rw [h₂, h₄, add_zero, C_0, zero_mul, add_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    zero_add]

/-- For a curve `y² = x³ + b x`: `θ ^ 2 = -b`. -/
lemma cm8Rn8_theta_sq (h₂ : W.a₂ = 0) (h₄ : W.a₄ = b) :
    cm8Rn8_theta W * cm8Rn8_theta W = -cm8Rn8_of W b := by
  have h : AdjoinRoot.mk (W.fCofactor 0) (X * X + C b) = 0 := by
    rw [AdjoinRoot.mk_eq_zero, cm8Rn8_fCofactor_zero h₂ h₄]
    exact ⟨1, by ring⟩
  rw [map_add, map_mul] at h
  have h' : cm8Rn8_theta W * cm8Rn8_theta W + cm8Rn8_of W b = 0 := h
  linear_combination h'

/-- For a curve `y² = x³ + b x` with `b ≠ 0`: an element `q` of the base field is a square in the
quadratic algebra `K[X] / (X ^ 2 + b)` iff `q` or `-b * q` is a square in the base field. -/
lemma cm8Rn8_isSquare_of_iff (h₂ : W.a₂ = 0) (h₄ : W.a₄ = b) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (q : K) : IsSquare (cm8Rn8_of W q) ↔ IsSquare q ∨ IsSquare (-b * q) := by
  constructor
  · rintro ⟨a, ha⟩
    -- `a = r θ + s`, and `(r θ + s) ^ 2 = (s ^ 2 - b r ^ 2) + 2 r s θ`
    obtain ⟨r, s, rfl⟩ := W.exists_mk_eq' a
    rw [cm8Rn8_mk_linear] at ha
    have hlin : AdjoinRoot.mk (W.fCofactor 0)
        (C (2 * r * s) * X + C (s ^ 2 - b * r ^ 2 - q)) = 0 := by
      rw [cm8Rn8_mk_linear]
      simp only [map_mul, map_sub, map_pow, map_ofNat]
      linear_combination (-1 : W.A' 0) * ha - (cm8Rn8_of W r) ^ 2 * cm8Rn8_theta_sq h₂ h₄
    -- a polynomial of degree at most `1` that is divisible by `X ^ 2 + b` vanishes
    have hzero := Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp hlin)
      (by rw [natDegree_fCofactor]; exact natDegree_linear_le.trans_lt one_lt_two)
    have h0 := congrArg (eval 0) hzero
    have h1 := congrArg (eval 1) hzero
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, mul_zero, zero_add, mul_one]
      at h0 h1
    have hrs : 2 * r * s = 0 := by linear_combination h1 - h0
    rcases mul_eq_zero.mp hrs with hr | rfl
    · obtain rfl : r = 0 := (mul_eq_zero.mp hr).resolve_left h2
      exact Or.inl ⟨s, by linear_combination -h0⟩
    · exact Or.inr ⟨b * r, by linear_combination b * h0⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨cm8Rn8_of W v, by rw [hv, map_mul]⟩
    · -- `q = -b (v / b) ^ 2` is the square of `(v / b) θ`
      refine ⟨cm8Rn8_of W (v / b) * cm8Rn8_theta W, ?_⟩
      have hvb : v / b * b = v := div_mul_cancel₀ v hb
      have hq : q = -(v / b * (v / b) * b) :=
        mul_left_cancel₀ hb (by linear_combination (-1 : K) * hv + (v / b * b + v) * hvb)
      rw [hq]
      simp only [map_mul, map_neg]
      linear_combination (-(cm8Rn8_of W (v / b)) ^ 2) * cm8Rn8_theta_sq h₂ h₄

/-- The key identity for a curve `y² = x³ + b x`: if `2 t x = t ^ 2 - b`, then
`2 t (x - θ) = (t - θ) ^ 2` in `K[X] / (X ^ 2 + b)`. -/
lemma cm8Rn8_key (h₂ : W.a₂ = 0) (h₄ : W.a₄ = b) {x t : K} (hrel : 2 * t * x = t ^ 2 - b) :
    (cm8Rn8_of W x - cm8Rn8_theta W) * cm8Rn8_of W (2 * t) =
      (cm8Rn8_of W t - cm8Rn8_theta W) * (cm8Rn8_of W t - cm8Rn8_theta W) := by
  have h2 := congrArg (cm8Rn8_of W) hrel
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h2 ⊢
  linear_combination h2 - cm8Rn8_theta_sq h₂ h₄

/-- For a curve `y² = x³ + b x`: if `2 t x = t ^ 2 - b`, then the second component (at the root
`0`) of a point `(x, y)` with `f(x) ≠ 0` is the class of the element `2 t` of the base field. -/
lemma cm8Rn8_pi2_of_param [DecidableEq K] [W.IsElliptic] [W.IsCharNeTwoNF] (h₂ : W.a₂ = 0)
    (h₄ : W.a₄ = b) (hx₀ : W.f.eval 0 = 0) {x y : K} (h : W.Nonsingular x y)
    (hf : W.f.eval x ≠ 0) {t : K} (ht : 2 * t ≠ 0) (hrel : 2 * t * x = t ^ 2 - b) :
    cm8Rn8_pi2 hx₀ (Multiplicative.ofAdd (Point.some x y h)) =
      cm8Rn8_cls (cm8Rn8_of W (2 * t)) (ht.isUnit.map (cm8Rn8_of W)) := by
  obtain ⟨hu, hπ⟩ := cm8Rn8_pi2_some hx₀ h hf (cm8Rn8_mk_sub W x)
  rw [hπ, cm8Rn8_cls_eq_iff]
  exact ⟨_, cm8Rn8_key h₂ h₄ hrel⟩

/-- Let `(x, y)` satisfy `y² = x³ + b x` with `b ≠ 0` and `x = u ^ 2 ≠ 0`. Then `t = y / u + x` is
nonzero and satisfies `2 t x = t ^ 2 - b`, and `2 t ((2 t) ^ 2 - 4 b)` is the square of
`4 t u`. -/
lemma cm8Rn8_exists_param {b x y u : K} (he : y ^ 2 = x ^ 3 + b * x) (hu : x = u * u)
    (hx : x ≠ 0) (hb : b ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ 2 * t * x = t ^ 2 - b ∧ (4 * t * u) ^ 2 = 2 * t * ((2 * t) ^ 2 - 4 * b) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hx (by rw [hu, mul_zero])
  have hw : (y / u) ^ 2 = x ^ 2 + b := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hu0), he, hu]
    ring
  have hrel : 2 * (y / u + x) * x = (y / u + x) ^ 2 - b := by linear_combination -hw
  refine ⟨y / u + x, fun h0 ↦ hb ?_, hrel,
    by linear_combination (8 * (y / u + x)) * hrel - (16 * (y / u + x) ^ 2) * hu⟩
  rw [h0] at hrel
  linear_combination hrel

end cm8Rn8_quadratic

/-! ### The curve `y² = x³ + 8x` -/

/-- The `x`-coordinate of a rational point of `y² = x³ + 8x` other than `(0, 0)` is a square or
twice a square. -/
lemma cm8Rn8_x_class {x y : ℚ} (h : y ^ 2 = x ^ 3 + 8 * x) (hx : x ≠ 0) :
    IsSquare x ∨ IsSquare (x * 8) := by
  obtain ⟨ε, hε, v, hv⟩ := cm8Rn8_rat_sq_class (α := 1) (β := 8) (k := 0) (l := 3)
    (by norm_num) (by norm_num) (x := x) (z := y) (by rw [h]; push_cast; ring)
  have hpos : 0 < x := by
    by_contra hneg
    have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hx
    linarith [sq_nonneg y, mul_pos (neg_pos.mpr hx') (show (0 : ℚ) < x ^ 2 + 8 by positivity)]
  rcases hε with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨v, by linear_combination hv⟩
  · exfalso
    linarith [mul_self_nonneg v]
  · exact Or.inr ⟨2 * v, by linear_combination 4 * hv⟩
  · exfalso
    linarith [mul_self_nonneg v]

section cm8Rn8_descent

open WeierstrassCurve.Affine Polynomial

attribute [local instance] isElliptic_En8

/-- The curve `En8` has the form `y ^ 2 = cubic`. -/
theorem cm8Rn8_isCharNeTwoNF : (En8 : WeierstrassCurve ℚ).IsCharNeTwoNF := ⟨rfl, rfl⟩

attribute [local instance] cm8Rn8_isCharNeTwoNF

/-! #### Elementary facts on the equation -/

/-- The Weierstrass equation of `En8` in explicit form. -/
lemma cm8Rn8_equation_iff (x y : ℚ) : En8.Equation x y ↔ y ^ 2 = x ^ 3 + 8 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 8 * x + 0 ↔ y ^ 2 = x ^ 3 + 8 * x
  constructor <;> intro h <;> linear_combination h

/-- The cubic `f = X ^ 3 + 8 X` of `En8`, evaluated at a rational number. -/
lemma cm8Rn8_eval_f (x : ℚ) : En8.f.eval x = x ^ 3 + 8 * x := by
  rw [eval_f]
  change x ^ 3 + 0 * x ^ 2 + 8 * x + 0 = x ^ 3 + 8 * x
  ring

/-- The only rational root of `f = X ^ 3 + 8 X` is `0`. -/
lemma cm8Rn8_eval_f_eq_zero_iff (x : ℚ) : En8.f.eval x = 0 ↔ x = 0 := by
  rw [cm8Rn8_eval_f]
  constructor
  · intro h
    have h' : x * (x ^ 2 + 8) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 (by positivity)
  · rintro rfl
    norm_num

/-- `0` is a root of `f = X ^ 3 + 8 X`. -/
lemma cm8Rn8_eval_f_zero : En8.f.eval 0 = 0 := (cm8Rn8_eval_f_eq_zero_iff 0).mpr rfl

/-- `f = X ^ 3 + 8 X` does not vanish at a nonzero rational number. -/
lemma cm8Rn8_eval_f_ne_zero {x : ℚ} (hx : x ≠ 0) : En8.f.eval x ≠ 0 :=
  fun h0 ↦ hx ((cm8Rn8_eval_f_eq_zero_iff x).mp h0)

/-- The point `T = (0, 0)` of order two is nonsingular. -/
lemma cm8Rn8_nonsingular_T : En8.Nonsingular 0 0 :=
  equation_iff_nonsingular.mp ((cm8Rn8_equation_iff 0 0).mpr (by norm_num))

/-- The point `G = (1, 3)` of infinite order is nonsingular. -/
lemma cm8Rn8_nonsingular_G : En8.Nonsingular 1 3 :=
  equation_iff_nonsingular.mp ((cm8Rn8_equation_iff 1 3).mpr (by norm_num))

/-- The rational points of `En8` killed by `2` are `0` and `T = (0, 0)`. -/
lemma cm8Rn8_card_ker : Nat.card (nsmulAddMonoidHom (α := En8.Point) 2).ker = 2 :=
  cm8Rn8_card_ker_two cm8Rn8_eval_f_eq_zero_iff

/-! #### The two components of the descent homomorphism -/

/-- The first component of the 2-descent homomorphism of `En8`, with values in the nonzero
rationals modulo squares. -/
noncomputable abbrev cm8Rn8_alpha : Multiplicative En8.Point →* Units.modPow ℚ 2 :=
  cm8Rn8_pi1 cm8Rn8_eval_f_zero

/-- The second component of the 2-descent homomorphism of `En8`, with values in the units of
`ℚ[X] / (X ^ 2 + 8)` modulo squares. -/
noncomputable abbrev cm8Rn8_beta : Multiplicative En8.Point →* Units.modPow (En8.A' 0) 2 :=
  cm8Rn8_pi2 cm8Rn8_eval_f_zero

/-- The value of `cm8Rn8_alpha` at a point `(x, y)` with `x ≠ 0` is the class of `x`. -/
lemma cm8Rn8_alpha_some {x y : ℚ} (h : En8.Nonsingular x y) (hx : x ≠ 0) :
    cm8Rn8_alpha (Multiplicative.ofAdd (Point.some x y h)) = cm8Rn8_cls x hx.isUnit :=
  cm8Rn8_pi1_some cm8Rn8_eval_f_zero h (cm8Rn8_eval_f_ne_zero hx) (sub_zero x) hx.isUnit

/-- The value of `cm8Rn8_alpha` at the point `T = (0, 0)` is the class of `8`. -/
lemma cm8Rn8_alpha_zero {y : ℚ} (h : En8.Nonsingular 0 y) :
    cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 0 y h)) =
      cm8Rn8_cls 8 (Ne.isUnit (by norm_num)) :=
  cm8Rn8_pi1_root cm8Rn8_eval_f_zero h
    (by change (3 : ℚ) * 0 ^ 2 + 2 * 0 * 0 + 8 = 8; norm_num) _

/-- If `2 t x = t ^ 2 - 8` with `t ≠ 0`, then the value of `cm8Rn8_beta` at a point `(x, y)` with
`x ≠ 0` is the class of the rational number `2 t`. -/
lemma cm8Rn8_beta_of_param {x y : ℚ} (h : En8.Nonsingular x y) (hx : x ≠ 0) {t : ℚ} (ht : t ≠ 0)
    (hrel : 2 * t * x = t ^ 2 - 8) :
    cm8Rn8_beta (Multiplicative.ofAdd (Point.some x y h)) =
      cm8Rn8_cls (cm8Rn8_of En8 (2 * t))
        ((mul_ne_zero two_ne_zero ht).isUnit.map (cm8Rn8_of En8)) :=
  cm8Rn8_pi2_of_param rfl rfl cm8Rn8_eval_f_zero h (cm8Rn8_eval_f_ne_zero hx)
    (mul_ne_zero two_ne_zero ht) hrel

/-- A rational number `q` is a square in `ℚ[X] / (X ^ 2 + 8)` iff `q` or `-8 q` is a rational
square. -/
lemma cm8Rn8_isSquare_of_En8_iff (q : ℚ) :
    IsSquare (cm8Rn8_of En8 q) ↔ IsSquare q ∨ IsSquare (-8 * q) :=
  cm8Rn8_isSquare_of_iff rfl rfl two_ne_zero (by norm_num) q

/-- If `s * (s ^ 2 - 32)` is a rational square, then `s` or `8 * s` is a square in
`ℚ[X] / (X ^ 2 + 8)`. -/
lemma cm8Rn8_isSquare_of_or {s z : ℚ} (h : z ^ 2 = s * (s ^ 2 - 32)) :
    IsSquare (cm8Rn8_of En8 s) ∨ IsSquare (cm8Rn8_of En8 (s * 8)) := by
  obtain ⟨ε, hε, v, hv⟩ := cm8Rn8_rat_sq_class (α := 1) (β := -32) (k := 0) (l := 5)
    (by norm_num) (by norm_num) (x := s) (z := z) (by rw [h]; push_cast; ring)
  rw [cm8Rn8_isSquare_of_En8_iff, cm8Rn8_isSquare_of_En8_iff]
  rcases hε with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl ⟨v, by linear_combination hv⟩)
  · exact Or.inr (Or.inr ⟨8 * v, by linear_combination 64 * hv⟩)
  · exact Or.inr (Or.inl ⟨2 * v, by linear_combination 4 * hv⟩)
  · exact Or.inl (Or.inr ⟨2 * v, by linear_combination 4 * hv⟩)

/-! #### The image of the descent homomorphism -/

/-- The first component takes at most two values: `1` and its value at `T = (0, 0)`. -/
lemma cm8Rn8_alpha_mem (P : En8.Point) :
    cm8Rn8_alpha (Multiplicative.ofAdd P) = 1 ∨
      cm8Rn8_alpha (Multiplicative.ofAdd P) =
        cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl (map_one cm8Rn8_alpha)
  · by_cases hx : x = 0
    · subst hx
      right
      rw [cm8Rn8_alpha_zero, cm8Rn8_alpha_zero]
    · rw [cm8Rn8_alpha_some h hx, cm8Rn8_alpha_zero]
      rcases cm8Rn8_x_class ((cm8Rn8_equation_iff x y).mp h.1) hx with hsq | hsq
      · exact Or.inl ((cm8Rn8_cls_eq_one_iff _).mpr hsq)
      · exact Or.inr ((cm8Rn8_cls_eq_iff _ _).mpr hsq)

/-- The values of the two components at the point `G = (1, 3)`: the first one is trivial and the
second one is the class of `8` (here `u = 1` and `t = 4`). -/
lemma cm8Rn8_alpha_beta_G :
    cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) = 1 ∧
      cm8Rn8_beta (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) =
        cm8Rn8_cls (cm8Rn8_of En8 (2 * 4))
          ((mul_ne_zero two_ne_zero (by norm_num)).isUnit.map (cm8Rn8_of En8)) := by
  refine ⟨?_, cm8Rn8_beta_of_param cm8Rn8_nonsingular_G one_ne_zero (by norm_num) (by norm_num)⟩
  rw [cm8Rn8_alpha_some _ one_ne_zero, cm8Rn8_cls_eq_one_iff]
  exact ⟨1, by norm_num⟩

/-- On the kernel of the first component, `μ` takes at most two values: `1` and its value at
`G = (1, 3)`. -/
lemma cm8Rn8_mu_of_alpha_eq_one (Q : En8.Point)
    (h1 : cm8Rn8_alpha (Multiplicative.ofAdd Q) = 1) :
    μ (Multiplicative.ofAdd Q) = 1 ∨
      μ (Multiplicative.ofAdd Q) =
        μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact Or.inl (map_one μ)
  · by_cases hx : x = 0
    · subst hx
      rw [cm8Rn8_alpha_zero, cm8Rn8_cls_eq_one_iff] at h1
      exact absurd h1 (by norm_num)
    · -- `x` is a nonzero square `u ^ 2`, and `t = y / u + x`
      have h1' := h1
      rw [cm8Rn8_alpha_some h hx, cm8Rn8_cls_eq_one_iff] at h1'
      obtain ⟨u, hu⟩ := h1'
      obtain ⟨t, ht0, hrel, hz⟩ :=
        cm8Rn8_exists_param ((cm8Rn8_equation_iff x y).mp h.1) hu hx (by norm_num)
      have hβ := cm8Rn8_beta_of_param h hx ht0 hrel
      obtain ⟨hG1, hG2⟩ := cm8Rn8_alpha_beta_G
      rcases cm8Rn8_isSquare_of_or (s := 2 * t) (z := 4 * t * u) (by linear_combination hz)
        with hsq | hsq
      · -- `2 t` is a square in `ℚ[X] / (X ^ 2 + 8)`: both components are trivial
        refine Or.inl (cm8Rn8_mu_eq_one cm8Rn8_eval_f_zero h1 ?_)
        change cm8Rn8_beta (Multiplicative.ofAdd (Point.some x y h)) = 1
        rw [hβ, cm8Rn8_cls_eq_one_iff]
        exact hsq
      · -- `16 t` is a square in `ℚ[X] / (X ^ 2 + 8)`: both components of `(x, y) + G` are trivial
        right
        have h3 : μ (Multiplicative.ofAdd (Point.some x y h) *
            Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) = 1 := by
          refine cm8Rn8_mu_eq_one cm8Rn8_eval_f_zero ?_ ?_
          · change cm8Rn8_alpha _ = 1
            rw [map_mul, h1, hG1, mul_one]
          · change cm8Rn8_beta _ = 1
            rw [map_mul, hβ, hG2, cm8Rn8_cls_mul, cm8Rn8_cls_eq_one_iff, ← map_mul]
            have e : 2 * t * (2 * 4) = 2 * t * 8 := by ring
            rw [e]
            exact hsq
        rw [map_mul] at h3
        rw [mul_eq_one_iff_eq_inv.mp h3, M.inv_eq_self]

/-- The image of `μ` is contained in `{1, μ(T), μ(G), μ(T) μ(G)}`. -/
lemma cm8Rn8_mu_mem (P : En8.Point) :
    μ (Multiplicative.ofAdd P) ∈
      ({1, μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)),
        μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)),
        μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) *
          μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G))} : Set En8.M) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases cm8Rn8_alpha_mem P with h1 | h1
  · rcases cm8Rn8_mu_of_alpha_eq_one P h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · -- the first component of `P + T` is trivial
    have h2 : cm8Rn8_alpha (Multiplicative.ofAdd
        (P + Point.some 0 0 cm8Rn8_nonsingular_T)) = 1 := by
      rw [ofAdd_add, map_mul, h1, cm8Rn8_modPow_mul_self]
    rcases cm8Rn8_mu_of_alpha_eq_one _ h2 with h | h
    · rw [ofAdd_add, map_mul] at h
      right; left
      rw [mul_eq_one_iff_eq_inv.mp h, M.inv_eq_self]
    · rw [ofAdd_add, map_mul] at h
      right; right; right
      rw [mul_comm, ← h, mul_assoc, M.mul_self, mul_one]

/-- The image of `μ` has four elements: `1`, `μ(T)`, `μ(G)` and `μ(T) μ(G)`. -/
lemma cm8Rn8_card_range : Nat.card (μ (W := En8)).range = 4 := by
  have h : Nat.card (μ (W := En8)).range = ((μ (W := En8)).range : Set En8.M).ncard := rfl
  have hset : ((μ (W := En8)).range : Set En8.M) =
      {1, μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)),
        μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)),
        μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) *
          μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G))} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨P', rfl⟩
      obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
      exact cm8Rn8_mu_mem P
    · intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  -- the values of the two components at `T` and `G`
  have hT1 := cm8Rn8_alpha_zero cm8Rn8_nonsingular_T
  obtain ⟨hG1, hG2⟩ := cm8Rn8_alpha_beta_G
  -- `μ(T) ≠ 1`: `8` is not a rational square
  have ha : μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) ≠ 1 := by
    intro h0
    have h1 : cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) = 1 := by
      rw [cm8Rn8_alpha, cm8Rn8_pi1, MonoidHom.comp_apply, h0, map_one]
    rw [hT1, cm8Rn8_cls_eq_one_iff] at h1
    exact absurd h1 (by norm_num)
  -- `μ(G) ≠ 1`: `8` is not a square in `ℚ[X] / (X ^ 2 + 8)`
  have hb : μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) ≠ 1 := by
    intro h0
    have h1 : cm8Rn8_beta (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) = 1 := by
      rw [cm8Rn8_beta, cm8Rn8_pi2, MonoidHom.comp_apply, h0, map_one]
    rw [hG2, cm8Rn8_cls_eq_one_iff, cm8Rn8_isSquare_of_En8_iff] at h1
    exact absurd h1 (by norm_num)
  -- `μ(T) ≠ μ(G)`: their first components differ
  have hab : μ (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) ≠
      μ (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) := by
    intro h0
    have h1 : cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 0 0 cm8Rn8_nonsingular_T)) =
        cm8Rn8_alpha (Multiplicative.ofAdd (Point.some 1 3 cm8Rn8_nonsingular_G)) := by
      rw [cm8Rn8_alpha, cm8Rn8_pi1, MonoidHom.comp_apply, MonoidHom.comp_apply, h0]
    rw [hT1, hG1, cm8Rn8_cls_eq_one_iff] at h1
    exact absurd h1 (by norm_num)
  rw [h, hset]
  exact cm8Rn8_ncard_four ha hb hab (M.mul_self _)

end cm8Rn8_descent

/-- The group of rational points of `En8` has rank one: by the Mordell-Weil theorem the number `4`
of elements of the image of the 2-descent homomorphism is `2 ^ rank` times the number `2` of
points killed by `2`. -/
theorem finrank_point_En8 : Module.finrank ℤ En8.Point = 1 := by
  haveI := isElliptic_En8
  haveI := cm8Rn8_isCharNeTwoNF
  have h := cm8Rn8_card_range_mu En8
  rw [cm8Rn8_card_range, cm8Rn8_card_ker] at h
  have h2 : 2 ^ Module.finrank ℤ En8.Point = 2 ^ 1 := by omega
  exact Nat.pow_right_injective le_rfl h2

end OMACM8

end cm8Rn8_piece

section cm8Tw_piece

namespace OMACM8




/-! Package Tw: arithmetic of the twisted coefficients `cmTw n = chi8Z n * OMACM.cmCoeff n` and
`cm2Tw n = chi8Z n * OMACM2.cm2Coeff n`.

The character `chi8Z` depends only on the residue class modulo `8` (`cm8Tw_chi8Z_mod`), so its
complete multiplicativity (`chi8Z_mul`) is a finite check (`cm8Tw_chi8Z_mul_aux`). It vanishes at
the even numbers (`cm8Tw_chi8Z_even`), its square is `1` at the odd numbers (`cm8Tw_chi8Z_sq`) and
its absolute value is at most `1` (`cm8Tw_abs_chi8Z_le`).

The statements on the twists are proved once, for the twist `n ↦ chi8Z n * c n` of an arbitrary
sequence `c : ℕ → ℤ` (the lemmas `cm8Tw_twist_*`):

* multiplicativity passes to the twist because `chi8Z` is completely multiplicative;
* the twist vanishes at the powers of `2` because `chi8Z` vanishes at the even numbers;
* for an odd prime `p` one has `chi8Z (p ^ k) = chi8Z p ^ k` and `chi8Z p ^ 2 = 1`, so that the
  recursion `c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - p * c (p ^ j)` passes to the twist;
* `|chi8Z n * c n| ≤ |c n|`, so that bounds pass to the twist, and the norm of each term of the
  twisted L-series is at most the norm of the corresponding term of the untwisted one, so that
  absolute convergence passes to the twist.

They are then applied to `c = OMACM.cmCoeff` and to `c = OMACM2.cm2Coeff`. -/

/-! #### The character `chi8Z` -/

/-- The value of `chi8Z` depends only on the residue class modulo `8`. -/
lemma cm8Tw_chi8Z_mod (n : ℕ) : chi8Z (n % 8) = chi8Z n := by
  unfold chi8Z
  rw [Nat.mod_mod]

/-- Multiplicativity of `chi8Z` on the residues modulo `8`: a finite check (64 cases). -/
lemma cm8Tw_chi8Z_mul_aux :
    ∀ a < 8, ∀ b < 8, chi8Z (a * b % 8) = chi8Z a * chi8Z b := by
  decide

/-- The value of `chi8Z` at `1`. -/
lemma cm8Tw_chi8Z_one : chi8Z 1 = 1 := by
  decide

/-- `chi8Z` vanishes at the even numbers. -/
lemma cm8Tw_chi8Z_even {n : ℕ} (h : n % 2 = 0) : chi8Z n = 0 := by
  unfold chi8Z
  rw [if_neg (by omega), if_neg (by omega)]

/-- `chi8Z` takes the values `1` and `-1` at the odd numbers. -/
lemma cm8Tw_chi8Z_odd {n : ℕ} (h : n % 2 = 1) : chi8Z n = 1 ∨ chi8Z n = -1 := by
  unfold chi8Z
  by_cases h1 : n % 8 = 1 ∨ n % 8 = 7
  · left
    rw [if_pos h1]
  · right
    rw [if_neg h1, if_pos (by omega)]

/-- The square of `chi8Z` at an odd number is `1`. -/
lemma cm8Tw_chi8Z_sq {n : ℕ} (h : n % 2 = 1) : chi8Z n ^ 2 = 1 := by
  rcases cm8Tw_chi8Z_odd h with h1 | h1 <;> rw [h1] <;> norm_num

/-- `chi8Z` is bounded by `1` in absolute value. -/
lemma cm8Tw_abs_chi8Z_le (n : ℕ) : |chi8Z n| ≤ 1 := by
  unfold chi8Z
  split_ifs <;> norm_num

theorem chi8Z_mul (m n : ℕ) : chi8Z (m * n) = chi8Z m * chi8Z n := by
  rw [← cm8Tw_chi8Z_mod (m * n), ← cm8Tw_chi8Z_mod m, ← cm8Tw_chi8Z_mod n, Nat.mul_mod]
  exact cm8Tw_chi8Z_mul_aux (m % 8) (Nat.mod_lt _ (by norm_num)) (n % 8)
    (Nat.mod_lt _ (by norm_num))

/-- `chi8Z` of a power is the power of `chi8Z`. -/
lemma cm8Tw_chi8Z_pow (n k : ℕ) : chi8Z (n ^ k) = chi8Z n ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cm8Tw_chi8Z_one]
  | succ k ih => rw [pow_succ, pow_succ, chi8Z_mul, ih]

/-- A prime different from `2` is odd. -/
lemma cm8Tw_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · exact h

/-! #### The twist of an arbitrary sequence by `chi8Z` -/

/-- Multiplicativity passes to the twist. -/
lemma cm8Tw_twist_mul (c : ℕ → ℤ) {m n : ℕ} (h : c (m * n) = c m * c n) :
    chi8Z (m * n) * c (m * n) = chi8Z m * c m * (chi8Z n * c n) := by
  rw [chi8Z_mul, h]
  ring

/-- The twist of a sequence vanishes at the powers of `2` with positive exponent. -/
lemma cm8Tw_twist_two_pow (c : ℕ → ℤ) (j : ℕ) :
    chi8Z (2 ^ (j + 1)) * c (2 ^ (j + 1)) = 0 := by
  have h2 : 2 ^ (j + 1) % 2 = 0 := by
    rw [pow_succ]
    omega
  rw [cm8Tw_chi8Z_even h2, zero_mul]

/-- The recursion at the powers of an odd prime passes to the twist. -/
lemma cm8Tw_twist_prime_pow (c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ)
    (h : c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - (p : ℤ) * c (p ^ j)) :
    chi8Z (p ^ (j + 2)) * c (p ^ (j + 2)) =
      chi8Z p * c p * (chi8Z (p ^ (j + 1)) * c (p ^ (j + 1))) -
        (p : ℤ) * (chi8Z (p ^ j) * c (p ^ j)) := by
  have hsq : chi8Z p ^ 2 = 1 := cm8Tw_chi8Z_sq (cm8Tw_prime_odd hp hp2)
  rw [cm8Tw_chi8Z_pow p (j + 2), cm8Tw_chi8Z_pow p (j + 1), cm8Tw_chi8Z_pow p j, h]
  linear_combination (-(p : ℤ) * chi8Z p ^ j * c (p ^ j)) * hsq

/-- The absolute value of a term of the twist is at most that of the term of the sequence. -/
lemma cm8Tw_twist_abs_le_abs (c : ℕ → ℤ) (n : ℕ) : |chi8Z n * c n| ≤ |c n| := by
  rw [abs_mul]
  calc |chi8Z n| * |c n| ≤ 1 * |c n| :=
        mul_le_mul_of_nonneg_right (cm8Tw_abs_chi8Z_le n) (abs_nonneg _)
    _ = |c n| := one_mul _

/-- The bound `3 * n` passes to the twist. -/
lemma cm8Tw_twist_abs_le (c : ℕ → ℤ) {n : ℕ} (h : |c n| ≤ 3 * n) :
    |chi8Z n * c n| ≤ 3 * n :=
  (cm8Tw_twist_abs_le_abs c n).trans h

/-- The norm of a term of the twist, as a complex number, is at most that of the term of the
sequence. -/
lemma cm8Tw_twist_norm_le (c : ℕ → ℤ) (n : ℕ) :
    ‖((chi8Z n * c n : ℤ) : ℂ)‖ ≤ ‖((c n : ℤ) : ℂ)‖ := by
  rw [Complex.norm_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast cm8Tw_twist_abs_le_abs c n

/-- Absolute convergence of the L-series passes to the twist. -/
lemma cm8Tw_twist_lseriesSummable (c : ℕ → ℤ) {s : ℂ}
    (h : LSeriesSummable (fun n : ℕ ↦ ((c n : ℤ) : ℂ)) s) :
    LSeriesSummable (fun n : ℕ ↦ ((chi8Z n * c n : ℤ) : ℂ)) s := by
  rw [LSeriesSummable, ← summable_norm_iff] at h ⊢
  exact h.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ LSeries.norm_term_le s (cm8Tw_twist_norm_le c n))

/-! #### The twist `cmTw` of `OMACM.cmCoeff` -/

theorem cmTw_zero : cmTw 0 = 0 := by
  unfold cmTw
  rw [OMACM.cmCoeff_zero, mul_zero]

theorem cmTw_one : cmTw 1 = 1 := by
  unfold cmTw
  rw [OMACM.cmCoeff_one, cm8Tw_chi8Z_one, mul_one]

theorem cmTw_mul {m n : ℕ} (h : m.Coprime n) : cmTw (m * n) = cmTw m * cmTw n := by
  unfold cmTw
  exact cm8Tw_twist_mul OMACM.cmCoeff (OMACM.cmCoeff_mul h)

theorem cmTw_two_pow (j : ℕ) : cmTw (2 ^ (j + 1)) = 0 := by
  unfold cmTw
  exact cm8Tw_twist_two_pow OMACM.cmCoeff j

theorem cmTw_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cmTw (p ^ (j + 2)) = cmTw p * cmTw (p ^ (j + 1)) - (p : ℤ) * cmTw (p ^ j) := by
  unfold cmTw
  exact cm8Tw_twist_prime_pow OMACM.cmCoeff hp hp2 j (OMACM.cmCoeff_prime_pow hp hp2 j)

theorem abs_cmTw_le (n : ℕ) : |cmTw n| ≤ 3 * n := by
  unfold cmTw
  exact cm8Tw_twist_abs_le OMACM.cmCoeff (OMACM.abs_cmCoeff_le n)

theorem lseriesSummable_cmTw {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cmTw n : ℤ) : ℂ)) s := by
  unfold cmTw
  exact cm8Tw_twist_lseriesSummable OMACM.cmCoeff (OMACM.lseriesSummable_cmCoeff hs)

/-! #### The twist `cm2Tw` of `OMACM2.cm2Coeff` -/

theorem cm2Tw_zero : cm2Tw 0 = 0 := by
  unfold cm2Tw
  rw [OMACM2.cm2Coeff_zero, mul_zero]

theorem cm2Tw_one : cm2Tw 1 = 1 := by
  unfold cm2Tw
  rw [OMACM2.cm2Coeff_one, cm8Tw_chi8Z_one, mul_one]

theorem cm2Tw_mul {m n : ℕ} (h : m.Coprime n) : cm2Tw (m * n) = cm2Tw m * cm2Tw n := by
  unfold cm2Tw
  exact cm8Tw_twist_mul OMACM2.cm2Coeff (OMACM2.cm2Coeff_mul h)

theorem cm2Tw_two_pow (j : ℕ) : cm2Tw (2 ^ (j + 1)) = 0 := by
  unfold cm2Tw
  exact cm8Tw_twist_two_pow OMACM2.cm2Coeff j

theorem cm2Tw_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cm2Tw (p ^ (j + 2)) = cm2Tw p * cm2Tw (p ^ (j + 1)) - (p : ℤ) * cm2Tw (p ^ j) := by
  unfold cm2Tw
  exact cm8Tw_twist_prime_pow OMACM2.cm2Coeff hp hp2 j (OMACM2.cm2Coeff_prime_pow hp hp2 j)

theorem abs_cm2Tw_le (n : ℕ) : |cm2Tw n| ≤ 3 * n := by
  unfold cm2Tw
  exact cm8Tw_twist_abs_le OMACM2.cm2Coeff (OMACM2.abs_cm2Coeff_le n)

theorem lseriesSummable_cm2Tw {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cm2Tw n : ℤ) : ℂ)) s := by
  unfold cm2Tw
  exact cm8Tw_twist_lseriesSummable OMACM2.cm2Coeff (OMACM2.lseriesSummable_cm2Coeff hs)

end OMACM8

end cm8Tw_piece

section cm8CntA_piece

namespace OMACM8



/-! Package CntA: the point counts modulo an odd prime `p` of `y² = x³ + x`, `y² = x³ - x` and
`y² = x³ + 4x` compared with those of `y² = x³ - 4x`.

Write `N d` for the number of points of `y² = x³ - d x` over `ZMod p` (the point at infinity
included), for an integer `d` not divisible by `p`, and `a d = p + 1 - N d`.

* `cm8CntA_card_point_gen`: `N d = p + 1` if `p % 4 = 3` (the character sum over `x` is odd), and
  `N d = p + 1 - 2 * A` with `A ^ 2 + B ^ 2 = p` if `p % 4 = 1` (Jacobsthal). Both come from the
  library: `OMACM2.cm2C_card_point_eq`, `OMACM2.cm2B_sum_char_odd`,
  `OMACM2.cm2B_exists_sq_add_sq_jac`.
* `cm8CntA_trace_eq_mul`: let `p % 4 = 1` and `e = (p - 1) / 4`. By `OMACM2.cm2C_trace_eq` the
  image of `a d` in `ZMod p` is `(2 * e).choose e * (-d) ^ e`. Hence, if `(-d) ^ e = ε * (-d') ^ e`
  in `ZMod p` for a sign `ε`, then `a d` and `ε * a d'` are congruent modulo `p`, and they are
  equal because both are twice a number whose square is at most `p` (`OMACM2.cm2K_eq_of_intCast_eq`
  and `OMACM2.cm2K_eq_neg_of_intCast_eq_neg`).
* In `ZMod p` with `p % 4 = 1`: `(-1) ^ e = chi8Z p` (`cm8CntA_neg_one_pow`),
  `4 ^ e = 2 ^ (p / 2) = chi8Z p` (`cm8CntA_four_pow`: Euler's criterion and the Legendre symbol
  of `2`, in the form `FiniteField.two_pow_card`), and so `(-4) ^ e = 1` (`cm8CntA_neg_four_pow`).

The three curves are the cases `d = -1`, `d = 1`, `d = -4`, compared with `d' = 4`.
All helper statements carry the tag `cm8CntA_` in their names. No result of another package of
the current project is used.
-/

/-- The value of `chi8Z` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    chi8Z p = (-1) ^ ((p - 1) / 4) := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, chi8Z, if_pos (Or.inl h8)]
  · have ho : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `chi8Z` is the character `χ₈` of Mathlib. -/
theorem cm8CntA_chi8Z_eq_chi8 (n : ℕ) : chi8Z n = ZMod.χ₈ n := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, chi8Z]
  split_ifs <;> omega

/-- `chi8Z` takes the value `1` or `-1` at a number that is `1` modulo `4`. -/
theorem cm8CntA_chi8Z_eq_or (p : ℕ) (hp : p % 4 = 1) : chi8Z p = 1 ∨ chi8Z p = -1 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · left
    rw [chi8Z, if_pos (Or.inl h8)]
  · right
    rw [chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

/-- `(-1) ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for `p % 4 = 1`. -/
theorem cm8CntA_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    (-1 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  rw [cm8CntA_chi8Z_eq_neg_one_pow p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- `4 ^ ((p - 1) / 4) = chi8Z p` in `ZMod p`, for a prime `p` with `p % 4 = 1`: Euler's criterion
and the value of the Legendre symbol of `2`. -/
theorem cm8CntA_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (4 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have h := FiniteField.two_pow_card hF
  rw [ZMod.card] at h
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  have he : 2 * ((p - 1) / 4) = p / 2 := by omega
  rw [h4, ← pow_mul, he, h, cm8CntA_chi8Z_eq_chi8]

/-- `(-4) ^ ((p - 1) / 4) = 1` in `ZMod p`, for a prime `p` with `p % 4 = 1`. -/
theorem cm8CntA_neg_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (-4 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h4 : (-4 : ZMod p) = -1 * 4 := by ring
  rw [h4, mul_pow, cm8CntA_neg_one_pow p hp, cm8CntA_four_pow p hp, ← Int.cast_mul]
  rcases cm8CntA_chi8Z_eq_or p hp with h | h <;> rw [h] <;> norm_num

/-- The number of points of `y² = x³ - d x` modulo an odd prime `p` not dividing `d`: it is
`p + 1` if `p % 4 = 3`, and `p + 1 - 2 * A` with `A ^ 2 + B ^ 2 = p` if `p % 4 = 1`. -/
theorem cm8CntA_card_point_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (p % 4 = 3 → (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hcard := OMACM2.cm2C_card_point_eq p hp2 d hd
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  · -- `p % 4 = 3`: the character sum vanishes
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = 0 :=
      OMACM2.cm2B_sum_char_odd hneg (fun x => x ^ 3 - (d : ZMod p) * x) (fun x => by ring)
    rw [hcard, hS, add_zero]
  · -- `p % 4 = 1`: Jacobsthal
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ :=
      OMACM2.cm2B_exists_sq_add_sq_jac hF hneg (neg_ne_zero.mpr hd)
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    have hS' : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = -(2 * A) := by
      rw [← hS]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      ring
    rw [hcard, hS']
    ring

/-- Comparison of the traces of Frobenius of `y² = x³ - d x` and `y² = x³ - d' x` modulo a prime
`p` with `p % 4 = 1` that divides neither `d` nor `d'`: if `(-d) ^ e = ε * (-d') ^ e` in `ZMod p`
with `e = (p - 1) / 4` and a sign `ε`, then the first trace is `ε` times the second. -/
theorem cm8CntA_trace_eq_mul (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d d' : ℤ)
    (hd : (d : ZMod p) ≠ 0) (hd' : (d' : ZMod p) ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : (-(d : ZMod p)) ^ ((p - 1) / 4) = (ε : ZMod p) * (-(d' : ZMod p)) ^ ((p - 1) / 4)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      ε * ((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d', 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := OMACM2.cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := OMACM2.cm2K_five_le p hp
  -- both traces are twice a number from a decomposition of `p` as a sum of two squares
  obtain ⟨A, B, hAB, hN⟩ := (cm8CntA_card_point_gen p hp2 d hd).2 hp
  obtain ⟨A', B', hAB', hN'⟩ := (cm8CntA_card_point_gen p hp2 d' hd').2 hp
  have e1 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A := by
    rw [hN]
    ring
  have e2 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d', 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A' := by
    rw [hN']
    ring
  -- their images in `ZMod p`
  have ht := OMACM2.cm2C_trace_eq p hp d hd
  have ht' := OMACM2.cm2C_trace_eq p hp d' hd'
  rw [e1, Int.cast_mul, Int.cast_ofNat] at ht
  rw [e2, Int.cast_mul, Int.cast_ofNat] at ht'
  rw [e1, e2]
  -- the congruence `A ≡ ε * A'` modulo `p`
  have key : (A : ZMod p) = (ε : ZMod p) * (A' : ZMod p) := by
    apply mul_left_cancel₀ h2
    linear_combination ht - (ε : ZMod p) * ht' +
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * h
  -- from the congruence to the equality
  rcases hε with rfl | rfl
  · have hA : A = A' := by
      apply OMACM2.cm2K_eq_of_intCast_eq hp5 hAB hAB'
      rw [key, Int.cast_one, one_mul]
    rw [hA, one_mul]
  · have hA : A = -A' := by
      apply OMACM2.cm2K_eq_neg_of_intCast_eq_neg hp5 hAB hAB'
      rw [key, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [hA]
    ring

/-- An odd prime is `1` or `3` modulo `4`. -/
theorem cm8CntA_mod_four (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.out.eq_two_or_odd
  omega

/-- `2` is nonzero modulo an odd prime. -/
theorem cm8CntA_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (OMACM2.cm2C_ringChar_ne_two p hp2)

/-- The image of the integer `1` is nonzero modulo a prime. -/
theorem cm8CntA_one_ne_zero (p : ℕ) [Fact p.Prime] : ((1 : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_one]
  exact one_ne_zero

/-- The image of the integer `-1` is nonzero modulo a prime. -/
theorem cm8CntA_neg_one_ne_zero (p : ℕ) [Fact p.Prime] : ((-1 : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_neg, Int.cast_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- The image of the integer `4` is nonzero modulo an odd prime. -/
theorem cm8CntA_four_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((4 : ℤ) : ZMod p) ≠ 0 := by
  have h2 := cm8CntA_two_ne_zero p hp2
  have h22 : ((4 : ℤ) : ZMod p) = 2 * 2 := by norm_num
  rw [h22]
  exact mul_ne_zero h2 h2

/-- The image of the integer `-4` is nonzero modulo an odd prime. -/
theorem cm8CntA_neg_four_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((-4 : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_neg]
  exact neg_ne_zero.mpr (cm8CntA_four_ne_zero p hp2)

/-- The curve `Wn1` in the form `y² = x³ - d x`, with `d = -1`. -/
theorem cm8CntA_Wn1_eq : Wn1 = (⟨0, 0, 0, -(-1), 0⟩ : WeierstrassCurve ℤ) := by
  rw [neg_neg]

/-- The curve `Wn4` in the form `y² = x³ - d x`, with `d = -4`. -/
theorem cm8CntA_Wn4_eq : Wn4 = (⟨0, 0, 0, -(-4), 0⟩ : WeierstrassCurve ℤ) := by
  rw [neg_neg]

theorem card_point_Wn1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (Wn1.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  have hd : ((-1 : ℤ) : ZMod p) ≠ 0 := cm8CntA_neg_one_ne_zero p
  have hd' : ((4 : ℤ) : ZMod p) ≠ 0 := cm8CntA_four_ne_zero p hp2
  rw [cm8CntA_Wn1_eq]
  rcases cm8CntA_mod_four p hp2 with hp | hp
  · -- `p % 4 = 1`: `(-(-1)) ^ e = 1 = (-4) ^ e`
    have h := cm8CntA_trace_eq_mul p hp (-1) 4 hd hd' 1 (Or.inl rfl) (by
      rw [Int.cast_neg, Int.cast_one, neg_neg, one_pow, one_mul, Int.cast_ofNat,
        cm8CntA_neg_four_pow p hp])
    linarith
  · -- `p % 4 = 3`: both curves have `p + 1` points
    rw [(cm8CntA_card_point_gen p hp2 (-1) hd).1 hp, (cm8CntA_card_point_gen p hp2 4 hd').1 hp]

theorem card_point_W1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (W1.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      chi8Z p * ((p : ℤ) + 1 -
        (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hd : ((1 : ℤ) : ZMod p) ≠ 0 := cm8CntA_one_ne_zero p
  have hd' : ((4 : ℤ) : ZMod p) ≠ 0 := cm8CntA_four_ne_zero p hp2
  rcases cm8CntA_mod_four p hp2 with hp | hp
  · -- `p % 4 = 1`: `(-1) ^ e = chi8Z p = chi8Z p * (-4) ^ e`
    exact cm8CntA_trace_eq_mul p hp 1 4 hd hd' (chi8Z p) (cm8CntA_chi8Z_eq_or p hp) (by
      rw [Int.cast_one, Int.cast_ofNat, cm8CntA_neg_four_pow p hp, mul_one,
        cm8CntA_neg_one_pow p hp])
  · -- `p % 4 = 3`: both curves have `p + 1` points
    rw [(cm8CntA_card_point_gen p hp2 1 hd).1 hp, (cm8CntA_card_point_gen p hp2 4 hd').1 hp]
    ring

theorem card_point_Wn4 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (Wn4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      chi8Z p * ((p : ℤ) + 1 -
        (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hd : ((-4 : ℤ) : ZMod p) ≠ 0 := cm8CntA_neg_four_ne_zero p hp2
  have hd' : ((4 : ℤ) : ZMod p) ≠ 0 := cm8CntA_four_ne_zero p hp2
  rw [cm8CntA_Wn4_eq]
  rcases cm8CntA_mod_four p hp2 with hp | hp
  · -- `p % 4 = 1`: `(-(-4)) ^ e = 4 ^ e = chi8Z p = chi8Z p * (-4) ^ e`
    exact cm8CntA_trace_eq_mul p hp (-4) 4 hd hd' (chi8Z p) (cm8CntA_chi8Z_eq_or p hp) (by
      rw [Int.cast_neg, Int.cast_ofNat, neg_neg, cm8CntA_neg_four_pow p hp, mul_one,
        cm8CntA_four_pow p hp])
  · -- `p % 4 = 3`: both curves have `p + 1` points
    rw [(cm8CntA_card_point_gen p hp2 (-4) hd).1 hp, (cm8CntA_card_point_gen p hp2 4 hd').1 hp]
    ring

end OMACM8

end cm8CntA_piece

section cm8CntB_piece

namespace OMACM8

-- Definitions of the interface file used by this package (same text as in the interface file).



/-! ### CntB: point counts of D = -8, -2, 8 compared with D = 2

For an integer `a` let `N a` be the number of points of `y ^ 2 = x ^ 3 + a * x` over `ZMod p`, the
point at infinity included, and let `t a = p + 1 - N a` be the trace of Frobenius. Here `p` is an
odd prime that does not divide `a`. The curve `OMACM2.W2` is the case `a = -2`, and `Wn8`, `Wn2`,
`W8` are the cases `a = 8`, `a = 2`, `a = -8`.

* If `p % 4 = 3` then `t a = 0` (`cm8CntB_trace_zero`): the character sum over `x` is odd.
* If `p % 4 = 1`, put `e = (p - 1) / 4`. Then `t a = 2 * A` with `A ^ 2 + B ^ 2 = p`
  (`cm8CntB_trace_exists`, Jacobsthal), and the image of `t a` in `ZMod p` is
  `(2 * e).choose e * a ^ e` (`cm8CntB_trace_cast`). Hence if `a ^ e = ε * a' ^ e` in `ZMod p`
  with `ε = 1` or `ε = -1`, then `t a = ε * t a'` (`cm8CntB_trace_eq_mul`): the two half traces
  are congruent modulo `p` up to the sign `ε` and both are small.
* In `ZMod p`, for `p % 4 = 1`: `(-1) ^ e = chi8Z p` (`cm8CntB_neg_one_pow`) and
  `4 ^ e = 2 ^ (p / 2) = chi8Z p` (`cm8CntB_four_pow`: Euler's criterion and the Legendre symbol
  of `2`). Hence `8 ^ e = (-2) ^ e` (`cm8CntB_eight_pow`), `2 ^ e = chi8Z p * (-2) ^ e`
  (`cm8CntB_two_pow`) and `(-8) ^ e = chi8Z p * (-2) ^ e` (`cm8CntB_neg_eight_pow`).

All helper statements carry the tag `cm8CntB_` in their names. No result of another package of the
current project is used; the library results used are `OMACM2.cm2C_ringChar_ne_two`,
`OMACM2.cm2C_card_point_eq`, `OMACM2.cm2C_trace_eq`, `OMACM2.cm2B_sum_char_odd`,
`OMACM2.cm2B_exists_sq_add_sq_jac`, `OMACM2.cm2K_two_ne_zero`, `OMACM2.cm2K_five_le`,
`OMACM2.cm2K_eq_of_intCast_eq` and `OMACM2.cm2K_eq_neg_of_intCast_eq_neg`. -/

/-- `2` is nonzero modulo an odd prime. -/
theorem cm8CntB_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (OMACM2.cm2C_ringChar_ne_two p hp2)

/-- The four coefficients `8`, `2`, `-8`, `-2` are nonzero modulo an odd prime. -/
theorem cm8CntB_cast_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((8 : ℤ) : ZMod p) ≠ 0 ∧ ((2 : ℤ) : ZMod p) ≠ 0 ∧ ((-8 : ℤ) : ZMod p) ≠ 0 ∧
      ((-2 : ℤ) : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cm8CntB_two_ne_zero p hp2
  have h8 : (8 : ZMod p) ≠ 0 := by
    have e : (8 : ZMod p) = 2 ^ 3 := by ring
    rw [e]
    exact pow_ne_zero 3 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.cast_ofNat]
    exact h8
  · rw [Int.cast_ofNat]
    exact h2
  · rw [Int.cast_neg, Int.cast_ofNat]
    exact neg_ne_zero.mpr h8
  · rw [Int.cast_neg, Int.cast_ofNat]
    exact neg_ne_zero.mpr h2

/-- An odd prime is `1` or `3` modulo `4`. -/
theorem cm8CntB_mod_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

/-- The number of points of the reduction of `y ^ 2 = x ^ 3 + a * x` modulo an odd prime `p` not
dividing `a` is `p + 1` plus the Jacobsthal sum, the sum of `χ (x * (x ^ 2 + a))` over `x`. -/
theorem cm8CntB_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + (a : ZMod p))) := by
  have hd : ((-a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr ha
  have h := OMACM2.cm2C_card_point_eq p hp2 (-a) hd
  rw [neg_neg] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  rw [Int.cast_neg]
  ring

/-- If `p % 4 = 3` then `y ^ 2 = x ^ 3 + a * x` has `p + 1` points modulo `p`: the trace of
Frobenius vanishes. -/
theorem cm8CntB_trace_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_three_mod_four hp]
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + (a : ZMod p))) = 0 :=
    OMACM2.cm2B_sum_char_odd hneg (fun x => x * (x ^ 2 + (a : ZMod p))) (fun x => by ring)
  rw [cm8CntB_card_point_eq p hp2 a ha, hS]
  ring

/-- If `p % 4 = 1` then the trace of Frobenius of `y ^ 2 = x ^ 3 + a * x` modulo `p` is `2 * A`
with `A ^ 2 + B ^ 2 = p` (Jacobsthal). -/
theorem cm8CntB_trace_exists (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hneg : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_one_mod_four hp]
  obtain ⟨A, B, hAB, hS⟩ := OMACM2.cm2B_exists_sq_add_sq_jac hF hneg ha
  rw [ZMod.card] at hAB
  refine ⟨A, B, hAB, ?_⟩
  rw [cm8CntB_card_point_eq p hp2 a ha, hS]
  ring

/-- If `p % 4 = 1` then the trace of Frobenius of `y ^ 2 = x ^ 3 + a * x` modulo `p`, read in
`ZMod p`, is `(2 * e choose e) * a ^ e` with `e = (p - 1) / 4`. -/
theorem cm8CntB_trace_cast (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    ((((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (a : ZMod p) ^ ((p - 1) / 4) := by
  have hd : ((-a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr ha
  have h := OMACM2.cm2C_trace_eq p hp (-a) hd
  rw [neg_neg, Int.cast_neg, neg_neg] at h
  exact h

/-- The comparison: if `p % 4 = 1`, `e = (p - 1) / 4` and `a ^ e = ε * a' ^ e` in `ZMod p` with
`ε = 1` or `ε = -1`, then the trace of Frobenius of `y ^ 2 = x ^ 3 + a * x` modulo `p` is `ε`
times the trace of Frobenius of `y ^ 2 = x ^ 3 + a' * x`. Indeed the two traces are `2 * A` and
`2 * A'` with `A ^ 2 + B ^ 2 = p = A' ^ 2 + B' ^ 2`, and `A = ε * A'` in `ZMod p`. -/
theorem cm8CntB_trace_eq_mul (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a a' ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (ha : (a : ZMod p) ≠ 0) (ha' : (a' : ZMod p) ≠ 0)
    (h : (a : ZMod p) ^ ((p - 1) / 4) = (ε : ZMod p) * (a' : ZMod p) ^ ((p - 1) / 4)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      ε * ((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a', 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have h2 : (2 : ZMod p) ≠ 0 := OMACM2.cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := OMACM2.cm2K_five_le p hp
  obtain ⟨A, B, hAB, hA⟩ := cm8CntB_trace_exists p hp a ha
  obtain ⟨A', B', hAB', hA'⟩ := cm8CntB_trace_exists p hp a' ha'
  have hc := cm8CntB_trace_cast p hp a ha
  have hc' := cm8CntB_trace_cast p hp a' ha'
  rw [hA, Int.cast_mul, Int.cast_ofNat] at hc
  rw [hA', Int.cast_mul, Int.cast_ofNat] at hc'
  rw [hA, hA']
  -- `2 * A = C * a ^ e = ε * (C * a' ^ e) = ε * (2 * A')` in `ZMod p`, with `C` the binomial
  have key : (A : ZMod p) = (ε : ZMod p) * (A' : ZMod p) := by
    apply mul_left_cancel₀ h2
    linear_combination hc +
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * h - (ε : ZMod p) * hc'
  rcases hε with rfl | rfl
  · rw [Int.cast_one, one_mul] at key
    rw [OMACM2.cm2K_eq_of_intCast_eq hp5 hAB hAB' key]
    ring
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at key
    rw [OMACM2.cm2K_eq_neg_of_intCast_eq_neg hp5 hAB hAB' key]
    ring

/-- `chi8Z p = 1` if `p % 8 = 1`. -/
theorem cm8CntB_chi8Z_one (p : ℕ) (h : p % 8 = 1) : chi8Z p = 1 := by
  unfold chi8Z
  rw [if_pos (Or.inl h)]

/-- `chi8Z p = -1` if `p % 8 = 5`. -/
theorem cm8CntB_chi8Z_five (p : ℕ) (h : p % 8 = 5) : chi8Z p = -1 := by
  unfold chi8Z
  rw [if_neg (by omega), if_pos (Or.inr h)]

/-- `chi8Z p` is `1` or `-1` if `p % 4 = 1`. -/
theorem cm8CntB_chi8Z_eq (p : ℕ) (hp : p % 4 = 1) : chi8Z p = 1 ∨ chi8Z p = -1 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · exact Or.inl (cm8CntB_chi8Z_one p h8)
  · exact Or.inr (cm8CntB_chi8Z_five p h8)

/-- `(-1) ^ ((p - 1) / 4) = chi8Z p` in `ZMod p` if `p % 4 = 1`: both sides are `1` if
`p % 8 = 1` and `-1` if `p % 8 = 5`. -/
theorem cm8CntB_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    (-1 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, cm8CntB_chi8Z_one p h8, Int.cast_one]
  · have ho : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, cm8CntB_chi8Z_five p h8, Int.cast_neg, Int.cast_one]

/-- `4 ^ ((p - 1) / 4) = 2 ^ (p / 2) = chi8Z p` in `ZMod p` for a prime `p` with `p % 4 = 1`
(Euler's criterion and the value of the Legendre symbol of `2`). -/
theorem cm8CntB_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (4 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hpe : p / 2 = 2 * ((p - 1) / 4) := by omega
  have h4 : (4 : ZMod p) = 2 ^ 2 := by ring
  have hleg : ((legendreSym p 2 : ℤ) : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
    have h := legendreSym.eq_pow p 2
    rw [Int.cast_ofNat] at h
    exact h
  rw [h4, ← pow_mul, ← hpe, ← hleg, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · rw [if_neg (by omega), if_pos (Or.inl h8), cm8CntB_chi8Z_one p h8]
  · rw [if_neg (by omega), if_neg (by omega), cm8CntB_chi8Z_five p h8]

/-- `8 ^ e = (-2) ^ e` in `ZMod p` for a prime `p` with `p % 4 = 1` and `e = (p - 1) / 4`:
indeed `8 = (-2) * ((-1) * 4)` and `(-1) ^ e * 4 ^ e = chi8Z p * chi8Z p = 1`. -/
theorem cm8CntB_eight_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (8 : ZMod p) ^ ((p - 1) / 4) = (-2 : ZMod p) ^ ((p - 1) / 4) := by
  have e : (8 : ZMod p) = -2 * (-1 * 4) := by ring
  have hsq : ((chi8Z p : ℤ) : ZMod p) * ((chi8Z p : ℤ) : ZMod p) = 1 := by
    rcases cm8CntB_chi8Z_eq p hp with h | h
    · rw [h, Int.cast_one, one_mul]
    · rw [h, Int.cast_neg, Int.cast_one, neg_mul_neg, one_mul]
  rw [e, mul_pow, mul_pow, cm8CntB_neg_one_pow p hp, cm8CntB_four_pow p hp, hsq, mul_one]

/-- `2 ^ e = chi8Z p * (-2) ^ e` in `ZMod p` if `p % 4 = 1` and `e = (p - 1) / 4`:
indeed `2 = (-1) * (-2)`. -/
theorem cm8CntB_two_pow (p : ℕ) (hp : p % 4 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) * (-2 : ZMod p) ^ ((p - 1) / 4) := by
  have e : (2 : ZMod p) = -1 * -2 := by ring
  rw [← cm8CntB_neg_one_pow p hp, ← mul_pow, ← e]

/-- `(-8) ^ e = chi8Z p * (-2) ^ e` in `ZMod p` for a prime `p` with `p % 4 = 1` and
`e = (p - 1) / 4`: indeed `-8 = 4 * (-2)`. -/
theorem cm8CntB_neg_eight_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (-8 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) * (-2 : ZMod p) ^ ((p - 1) / 4) := by
  have e : (-8 : ZMod p) = 4 * -2 := by ring
  rw [← cm8CntB_four_pow p hp, ← mul_pow, ← e]

theorem card_point_Wn8 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (Wn8.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      (Nat.card (OMACM2.W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  obtain ⟨h8, -, -, hn2⟩ := cm8CntB_cast_ne_zero p hp2
  have key : (p : ℤ) + 1 - (Nat.card (Wn8.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      (p : ℤ) + 1 -
        (Nat.card (OMACM2.W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    rcases cm8CntB_mod_four p hp2 with hp | hp
    · have h := cm8CntB_trace_eq_mul p hp 8 (-2) 1 (Or.inl rfl) h8 hn2 (by
        rw [Int.cast_ofNat, Int.cast_one, one_mul, Int.cast_neg, Int.cast_ofNat]
        exact cm8CntB_eight_pow p hp)
      rw [one_mul] at h
      exact h
    · rw [cm8CntB_trace_zero p hp 8 h8]
      exact (cm8CntB_trace_zero p hp (-2) hn2).symm
  exact sub_right_inj.mp key

theorem card_point_Wn2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (Wn2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      chi8Z p * ((p : ℤ) + 1 -
        (Nat.card (OMACM2.W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  obtain ⟨-, h2, -, hn2⟩ := cm8CntB_cast_ne_zero p hp2
  rcases cm8CntB_mod_four p hp2 with hp | hp
  · exact cm8CntB_trace_eq_mul p hp 2 (-2) (chi8Z p) (cm8CntB_chi8Z_eq p hp) h2 hn2 (by
      rw [Int.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
      exact cm8CntB_two_pow p hp)
  · rw [cm8CntB_trace_zero p hp 2 h2]
    exact (mul_eq_zero_of_right _ (cm8CntB_trace_zero p hp (-2) hn2)).symm

theorem card_point_W8 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (W8.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      chi8Z p * ((p : ℤ) + 1 -
        (Nat.card (OMACM2.W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  obtain ⟨-, -, hn8, hn2⟩ := cm8CntB_cast_ne_zero p hp2
  rcases cm8CntB_mod_four p hp2 with hp | hp
  · exact cm8CntB_trace_eq_mul p hp (-8) (-2) (chi8Z p) (cm8CntB_chi8Z_eq p hp) hn8 hn2 (by
      rw [Int.cast_neg, Int.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
      exact cm8CntB_neg_eight_pow p hp)
  · rw [cm8CntB_trace_zero p hp (-8) hn8]
    exact (mul_eq_zero_of_right _ (cm8CntB_trace_zero p hp (-2) hn2)).symm

end OMACM8

end cm8CntB_piece

section cm8P2a_piece

namespace OMACM8

/- Package P2a of the project on the curves y^2 = x^3 - D x over the rationals: additive reduction
  at the prime 2 for the three curves y^2 = x^3 - x, y^2 = x^3 + x and y^2 = x^3 + 2x. The
  coefficients of the L-function of Mathlib at the powers of 2 vanish.

  The package theorems are LFunction_E1_two_pow, LFunction_En1_two_pow and LFunction_En2_two_pow,
  at the end of the file; the helper lemmas are named cm8P2a_*. The three theorems are special
  cases of one statement for the curve y^2 = x^3 + a x, where a is an integer that is not
  divisible by 4 (cm8P2a_LFunction_two_pow). The file is the analogue of the file cm2F_final.lean
  of the project on the curve y^2 = x^3 - 2x (namespace OMACM2), whose general lemmas are used
  from the library. Outline of the proof:
  (1) the coefficient of the L-function at 2 ^ k is the coefficient of index k of the local
      power series at the place of 2 (OMACM2.cm2F_LFunction_prime_pow);
  (2) the maximal ideal of the completed integers at the place of 2 is generated by 2
      (OMACM2.cm2F_maximalIdeal_two);
  (3) over a discrete valuation ring with uniformizer 2 the equation y^2 = x^3 + a x is minimal
      when 4 does not divide a: its discriminant is -2 ^ 6 * a ^ 3, and the discriminant of an
      integral Weierstrass equation changes by the twelfth power of the parameter u of the
      variable change, so that a variable change to an integral equation with a discriminant of
      smaller order would force 2 ^ 6 to divide a ^ 3, that is 4 to divide a
      (cm8P2a_isMinimal_of_uniformizer_two); its invariant c4 is -48 * a, and both the
      discriminant and c4 are divisible by 2;
  (4) an integer that is not divisible by 4 is not divisible by 4 in such a ring
      (cm8P2a_not_four_dvd_intCast);
  (5) two minimal equations are related by a variable change whose parameter u has valuation 1,
      so the minimal equation chosen by Mathlib has a discriminant and an invariant c4 of positive
      order as well: the reduction is neither good nor multiplicative and the local polynomial
      is 1 (OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal, cm8P2a_localPolynomial_two);
  (6) the inverse of the power series 1 is 1, whose coefficients of positive index vanish.
  This package uses no result of the other packages of the project. -/


section cm8P2a_MinimalInvariance

/- Minimality of the equation y^2 = x^3 + a x over a discrete valuation ring with
  uniformizer 2. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not a unit. -/
lemma cm8P2a_not_isUnit_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    ¬ IsUnit (2 : R) :=
  (OMACM2.cm2F_not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not zero. -/
lemma cm8P2a_two_ne_zero (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    (2 : R) ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [h2, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is prime. -/
lemma cm8P2a_prime_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    Prime (2 : R) := by
  rw [← Ideal.span_singleton_prime (cm8P2a_two_ne_zero h2), ← h2]
  infer_instance

/-- In a discrete valuation ring with uniformizer `2`, an element whose cube is divisible by
  `2 ^ 6` is divisible by `4`. -/
lemma cm8P2a_four_dvd_of_cube (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    {a c : R} (h : a ^ 3 = 64 * c) : (4 : R) ∣ a := by
  have h2ne := cm8P2a_two_ne_zero h2
  have h2p := cm8P2a_prime_two h2
  obtain ⟨b, rfl⟩ : (2 : R) ∣ a := h2p.dvd_of_dvd_pow ⟨32 * c, by rw [h]; ring⟩
  have h8 : (8 : R) ≠ 0 := by
    have h' : (8 : R) = 2 ^ 3 := by norm_num
    rw [h']
    exact pow_ne_zero 3 h2ne
  have hb : b ^ 3 = 2 * (4 * c) := by
    apply mul_left_cancel₀ h8
    linear_combination h
  obtain ⟨d, rfl⟩ : (2 : R) ∣ b := h2p.dvd_of_dvd_pow ⟨4 * c, hb⟩
  exact ⟨d, by ring⟩

/-- The Weierstrass equation `y ^ 2 = x ^ 3 + a x` over a discrete valuation ring with uniformizer
  `2` is minimal as soon as `a` is not divisible by `4`, and the valuations of its discriminant
  `-64 a ^ 3` and of its invariant `c₄ = -48 a` are smaller than `1`. Indeed a variable change
  with parameter `u` to another integral equation with a discriminant of smaller order would
  have `u` of positive order, and the new discriminant times `u ^ 12` would be `-2 ^ 6 a ^ 3`, so
  that `2 ^ 6` would divide `a ^ 3` and `4` would divide `a`. -/
theorem cm8P2a_isMinimal_of_uniformizer_two
    (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (a : R) (ha : ¬ (4 : R) ∣ a) :
    IsMinimal R ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have h2ne : (2 : R) ≠ 0 := cm8P2a_two_ne_zero h2
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, a, 0⟩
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
      have hΔ₁ : W₁.Δ * (2 * r') ^ 12 = -64 * a ^ 3 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h64 : (64 : R) ≠ 0 := by
        have h : (64 : R) = 2 ^ 6 := by norm_num
        rw [h]
        exact pow_ne_zero 6 h2ne
      have ha3 : a ^ 3 = 64 * (-(r' ^ 12 * W₁.Δ)) := by
        apply mul_left_cancel₀ h64
        linear_combination hΔ₁
      exact ha (cm8P2a_four_dvd_of_cube h2 ha3)
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -64 * a ^ 3 ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨-32 * a ^ 3, by ring⟩
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -48 * a ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact ⟨-24 * a, by ring⟩

/-- In a discrete valuation ring with uniformizer `2`, an odd integer is not divisible by `2`. -/
lemma cm8P2a_not_two_dvd_intCast (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    {b : ℤ} (hb : Odd b) : ¬ (2 : R) ∣ (b : R) := by
  obtain ⟨k, rfl⟩ := hb
  intro h
  have h1 : (2 : R) ∣ 1 := by
    have h' : (2 : R) ∣ 2 * (k : R) + 1 := by
      simpa using h
    exact (dvd_add_right (dvd_mul_right 2 (k : R))).mp h'
  exact cm8P2a_not_isUnit_two h2 (isUnit_of_dvd_one h1)

/-- In a discrete valuation ring with uniformizer `2`, an integer that is not divisible by `4`
  is not divisible by `4` in the ring. -/
lemma cm8P2a_not_four_dvd_intCast (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    {a : ℤ} (ha : ¬ (4 : ℤ) ∣ a) : ¬ (4 : R) ∣ (a : R) := by
  have h2ne := cm8P2a_two_ne_zero h2
  intro h
  rcases Int.even_or_odd a with hev | hodd
  · obtain ⟨b, rfl⟩ := hev.two_dvd
    have hbodd : Odd b := by
      rw [← Int.not_even_iff_odd]
      intro hbe
      obtain ⟨c, rfl⟩ := hbe.two_dvd
      exact ha ⟨c, by ring⟩
    obtain ⟨c, hc⟩ := h
    apply cm8P2a_not_two_dvd_intCast h2 hbodd
    refine ⟨c, mul_left_cancel₀ h2ne ?_⟩
    have hc' : (2 : R) * (b : R) = 4 * c := by
      simpa using hc
    linear_combination hc'
  · exact cm8P2a_not_two_dvd_intCast h2 hodd (dvd_trans ⟨2, by norm_num⟩ h)

end cm8P2a_MinimalInvariance

section cm8P2a_Rationals

/- The place of 2 of the rationals. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The local polynomial at `2` of the curve `y ^ 2 = x ^ 3 + a x` over the rationals, where `a`
  is an integer that is not divisible by `4`, is `1`: the reduction is additive. -/
theorem cm8P2a_localPolynomial_two (a : ℤ) (ha : ¬ (4 : ℤ) ∣ a) :
    ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  obtain ⟨hmin, hΔ, hc₄⟩ := cm8P2a_isMinimal_of_uniformizer_two (R := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) OMACM2.cm2F_maximalIdeal_two (a : v.adicCompletionIntegers ℚ)
    (cm8P2a_not_four_dvd_intCast OMACM2.cm2F_maximalIdeal_two ha)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (dvd_zero 4)
  have hE : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    have hΔ' : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).Δ = -64 * (a : ℚ) ^ 3 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [WeierstrassCurve.isElliptic_iff, hΔ', isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast ha0))
  have hell : ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  refine OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄ 1 ?_
  rw [one_smul]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]

/-- The coefficients of the L-function of the curve `y ^ 2 = x ^ 3 + a x` over the rationals at
  the powers of `2` vanish when `a` is an integer that is not divisible by `4`: the local power
  series at the place of `2` is the inverse of the local polynomial `1`, that is `1`, and the
  coefficient of the L-function at `2 ^ (j + 1)` is its coefficient of index `j + 1`. -/
theorem cm8P2a_LFunction_two_pow (a : ℤ) (ha : ¬ (4 : ℤ) ∣ a) (j : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (2 ^ (j + 1)) = 0 := by
  have h := OMACM2.cm2F_LFunction_prime_pow (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ)
    ⟨2, Nat.prime_two⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [cm8P2a_localPolynomial_two a ha, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end cm8P2a_Rationals

/- The final statements: the cases a = -1, a = 1 and a = 2 of the general statement. -/

theorem LFunction_E1_two_pow (j : ℕ) : E1.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2a_LFunction_two_pow (-1) (by decide) j
  rwa [Int.cast_neg, Int.cast_one] at h

theorem LFunction_En1_two_pow (j : ℕ) : En1.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2a_LFunction_two_pow 1 (by decide) j
  rwa [Int.cast_one] at h

theorem LFunction_En2_two_pow (j : ℕ) : En2.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2a_LFunction_two_pow 2 (by decide) j
  rwa [Int.cast_ofNat] at h

end OMACM8

end cm8P2a_piece

section cm8P2b_piece

namespace OMACM8

/- Package P2b of the project on the curves y^2 = x^3 - D x over the rationals: additive reduction
  at the prime 2 of the three curves y^2 = x^3 + 4x, y^2 = x^3 - 8x, y^2 = x^3 + 8x. The
  coefficients of the L-function of Mathlib at the powers of 2 vanish.

  The package theorems are LFunction_En4_two_pow, LFunction_E8_two_pow, LFunction_En8_two_pow, at
  the end of the file; the helper lemmas are named cm8P2b_*. The file follows the file
  cmE_final.lean of the first project (curve y^2 = x^3 - 4x, namespace OMACME), whose general
  lemmas are used from the library, and proves one general statement,
  cm8P2b_LFunction_two_pow_of_minimal, for a Weierstrass equation with integer coefficients, and
  its special case cm8P2b_LFunction_two_pow for the curves y^2 = x^3 + a x with an integer a
  that is not a multiple of 16, from which the three curves are deduced (and also the curve
  y^2 = x^3 - 4x of the first project: cm8P2b_LFunction_E4_two_pow). Outline of the proof:
  (1) the coefficient of the L-function at 2 ^ k is the coefficient of index k of the local
      power series at the place of 2 (OMACME.LFunction_prime_pow);
  (2) the maximal ideal of the completed integers at the place of 2 is generated by 2
      (OMACME.maximalIdeal_two);
  (3) over a discrete valuation ring with uniformizer 2, a variable change with a parameter u of
      positive order between two integral Weierstrass equations divides the discriminant by
      (2 r) ^ 12 and the invariant c4 by (2 r) ^ 4 for some r in the ring
      (cm8P2b_exists_of_val_u_lt_one); an integral equation for which no such division is
      possible is minimal (cm8P2b_isMinimal_of_forall). This is the case if 2 ^ 12 does not
      divide the discriminant (cm8P2b_isMinimal_of_Δ);
  (4) the invariant c4 of an integral Weierstrass equation over such a ring is a unit or a
      multiple of 16 (OMACME.isUnit_c₄_or_sixteen_dvd_c₄). Hence an integral equation whose
      invariant c4 is a multiple of 2 ^ 5 and not a multiple of 2 ^ 8 is minimal
      (cm8P2b_isMinimal_of_c₄): if c4 = c1 (2 r) ^ 4 with c1 a unit, then r is not a unit and
      2 ^ 8 divides c4, and if c1 is a multiple of 16, then again 2 ^ 8 divides c4.
      For the three curves the discriminants are -2 ^ 12, 2 ^ 15, -2 ^ 15 and
      c4 = -2 ^ 6 * 3, 2 ^ 7 * 3, -2 ^ 7 * 3;
  (5) if moreover 2 divides the discriminant and c4, their valuations are smaller than 1, so the
      local polynomial is 1
      (cm8P2b_localPolynomial_eq_one, using OMACME.localPolynomial_eq_one_of_isMinimal);
  (6) the divisibility conditions are stated over the integers and transported to the completed
      integers at the place of 2: in a discrete valuation ring with uniformizer 2, an integer is
      divisible by 2 ^ k if and only if it is so in the integers
      (cm8P2b_two_pow_dvd_intCast_iff, cm8P2b_localPolynomial_two);
  (7) the inverse of the power series 1 is 1, whose coefficients of positive index vanish
      (cm8P2b_LFunction_two_pow_of_minimal);
  (8) for the equation y^2 = x^3 + a x the discriminant is -64 a ^ 3 and c4 = -48 a: if a is odd,
      2 ^ 12 does not divide the discriminant, and if a is even and not a multiple of 16, then
      2 ^ 5 divides c4 and 2 ^ 8 does not (cm8P2b_LFunction_two_pow).
  This package uses no result of the other packages of the current project. -/


section cm8P2b_MinimalInvariance

/- Minimal Weierstrass equations over a discrete valuation ring with uniformizer 2. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not a unit. -/
lemma cm8P2b_not_isUnit_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    ¬ IsUnit (2 : R) :=
  (OMACME.not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl

/-- In a discrete valuation ring with uniformizer `2`, the element `2` is not zero. -/
lemma cm8P2b_two_ne_zero (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    (2 : R) ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [h2, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- In a discrete valuation ring with uniformizer `2`, an integer that is divisible by `2 ^ k` in
  the ring is divisible by `2 ^ k` in the integers. -/
lemma cm8P2b_two_pow_dvd_of_intCast (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) (h : (2 : R) ^ k ∣ (n : R)) : (2 : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h2n : (2 : ℤ) ∣ n := by
      by_contra hn
      have hodd : Odd n := Int.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
      obtain ⟨t, rfl⟩ := hodd
      have h2d : (2 : R) ∣ ((2 * t + 1 : ℤ) : R) :=
        (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans h
      have h1 : (2 : R) ∣ 1 := by
        have e : (1 : R) = ((2 * t + 1 : ℤ) : R) - 2 * (t : R) := by
          push_cast
          ring
        rw [e]
        exact dvd_sub h2d (dvd_mul_right 2 _)
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_one h1)
    obtain ⟨m, rfl⟩ := h2n
    obtain ⟨d, hd⟩ := h
    have hm : (2 : R) ^ k ∣ (m : R) := by
      refine ⟨d, ?_⟩
      apply mul_left_cancel₀ (cm8P2b_two_ne_zero h2)
      have e : (2 : R) * (m : R) = ((2 * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih m hm)

/-- In a discrete valuation ring with uniformizer `2`, an integer is divisible by `2 ^ k` in the
  ring if and only if it is divisible by `2 ^ k` in the integers. -/
lemma cm8P2b_two_pow_dvd_intCast_iff (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) : (2 : R) ^ k ∣ (n : R) ↔ (2 : ℤ) ^ k ∣ n := by
  refine ⟨cm8P2b_two_pow_dvd_of_intCast h2 k n, fun h => ?_⟩
  have h' := Int.cast_dvd_cast (α := R) ((2 : ℤ) ^ k) n h
  rwa [Int.cast_pow, Int.cast_ofNat] at h'

/-- Over a discrete valuation ring with uniformizer `2`, a variable change between two integral
  Weierstrass equations whose parameter `u` has valuation smaller than `1` divides the
  discriminant by `(2 r) ^ 12` and the invariant `c₄` by `(2 r) ^ 4`, for some `r` in the ring. -/
lemma cm8P2b_exists_of_val_u_lt_one (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ W₁ : WeierstrassCurve R) (C : VariableChange K)
    (hW₁ : C • W₀.map (algebraMap R K) = W₁.map (algebraMap R K))
    (hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) < 1) :
    ∃ r : R, W₁.Δ * (2 * r) ^ 12 = W₀.Δ ∧ W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
  have hrm : r ∈ IsLocalRing.maximalIdeal R := by
    rw [← hr] at hlt
    exact (valuation_lt_one_iff_mem _ _).mp hlt
  rw [h2, Ideal.mem_span_singleton] at hrm
  obtain ⟨r', rfl⟩ := hrm
  have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (2 * r') = 1 := by
    rw [hr]
    exact Units.inv_mul C.u
  refine ⟨r', ?_, ?_⟩
  · apply IsFractionRing.injective R K
    have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
      simpa only [map_Δ] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
  · apply IsFractionRing.injective R K
    have h1 := variableChange_c₄ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.c₄ = ((C.u⁻¹ : Kˣ) : K) ^ 4 * algebraMap R K W₀.c₄ := by
      simpa only [map_c₄] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation is
  minimal as soon as there is no integral Weierstrass equation whose discriminant is the
  quotient of its discriminant by some `(2 r) ^ 12` and whose invariant `c₄` is the quotient of
  its invariant `c₄` by `(2 r) ^ 4`. -/
theorem cm8P2b_isMinimal_of_forall (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R)
    (h : ∀ (W₁ : WeierstrassCurve R) (r : R),
      W₁.Δ * (2 * r) ^ 12 = W₀.Δ → W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ → False) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨hint1, fun C hC _ => ?_⟩⟩
  obtain ⟨W₁, hW₁⟩ := hC.integral
  have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hΔ₁, hc₁⟩ := cm8P2b_exists_of_val_u_lt_one h2 W₀ W₁ C hW₁ hlt
    exact h W₁ r hΔ₁ hc₁
  refine Subtype.coe_le_coe.mp ?_
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation whose
  discriminant is not a multiple of `2 ^ 12` is minimal. -/
theorem cm8P2b_isMinimal_of_Δ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (hΔ : ¬ (2 : R) ^ 12 ∣ W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) :=
  cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r hΔ₁ _ =>
    hΔ ⟨W₁.Δ * r ^ 12, by rw [← hΔ₁]; ring⟩

/-- Over a discrete valuation ring with uniformizer `2`, an integral Weierstrass equation whose
  invariant `c₄` is a multiple of `2 ^ 5` and not a multiple of `2 ^ 8` is minimal. Indeed the
  invariant `c₄` of an integral Weierstrass equation is a unit or a multiple of `16`. If
  `c₄ = c₁ (2 r) ^ 4` where `c₁` is a unit, then `r` is not a unit, since `c₄` is a multiple of
  `2 ^ 5`, hence `c₄` is a multiple of `2 ^ 8`; if `c₁` is a multiple of `16`, then `c₄` is a
  multiple of `2 ^ 8` as well. -/
theorem cm8P2b_isMinimal_of_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (h5 : (2 : R) ^ 5 ∣ W₀.c₄) (h8 : ¬ (2 : R) ^ 8 ∣ W₀.c₄) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  refine cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r _ hc₁ => ?_
  rcases OMACME.isUnit_c₄_or_sixteen_dvd_c₄ h2 W₁ with hcu | ⟨d, hd⟩
  · have hr : ¬ IsUnit r := by
      intro hr
      obtain ⟨e, he⟩ := h5
      have h16 : (2 : R) ^ 4 ≠ 0 := pow_ne_zero 4 (cm8P2b_two_ne_zero h2)
      have h2e : W₁.c₄ * r ^ 4 = 2 * e := by
        apply mul_left_cancel₀ h16
        linear_combination hc₁ + he
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_unit ⟨e, h2e⟩ (hcu.mul (hr.pow 4)))
    obtain ⟨s, rfl⟩ := (OMACME.not_isUnit_iff_two_dvd h2 r).mp hr
    exact h8 ⟨W₁.c₄ * s ^ 4, by rw [← hc₁]; ring⟩
  · exact h8 ⟨d * r ^ 4, by rw [← hc₁, hd]; ring⟩

/-- The local polynomial of an elliptic curve over the fraction field of a discrete valuation
  ring with uniformizer `2` is `1` as soon as the curve has a minimal integral Weierstrass
  equation whose discriminant and whose invariant `c₄` are multiples of `2`: the reduction is
  additive. -/
theorem cm8P2b_localPolynomial_eq_one (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (V : WeierstrassCurve K) [V.IsElliptic] (W₀ : WeierstrassCurve R)
    (hV : V = W₀.map (algebraMap R K)) (hmin : IsMinimal R (W₀.map (algebraMap R K)))
    (hΔ : (2 : R) ∣ W₀.Δ) (hc₄ : (2 : R) ∣ W₀.c₄) : V.localPolynomial R = 1 := by
  refine OMACME.localPolynomial_eq_one_of_isMinimal V (W₀.map (algebraMap R K)) ?_ ?_ 1
    (by rw [one_smul, hV])
  · rw [map_Δ]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change W₀.Δ ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact hΔ
  · rw [map_c₄]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change W₀.c₄ ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact hc₄

end cm8P2b_MinimalInvariance

section cm8P2b_Rationals

/- The place of 2 of the rationals. -/

open WeierstrassCurve IsDedekindDomain NumberField

/-- The local polynomial at `2` of an elliptic curve over the rationals is `1` as soon as the
  curve has a Weierstrass equation with integer coefficients whose discriminant and whose
  invariant `c₄` are even, and such that `2 ^ 12` does not divide the discriminant, or `2 ^ 5`
  divides `c₄` and `2 ^ 8` does not: the equation is minimal at `2` and the reduction is
  additive. -/
theorem cm8P2b_localPolynomial_two (W : WeierstrassCurve ℤ) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (2 : ℤ) ∣ W.Δ) (hc₄ : (2 : ℤ) ∣ W.c₄)
    (hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄)) :
    ((W.map (Int.castRingHom ℚ)).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have h2 : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) = Ideal.span {2} :=
    OMACME.maximalIdeal_two
  have hE : (W.map (Int.castRingHom ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
    simpa using hΔ0
  have hell : ((W.map (Int.castRingHom ℚ)).baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((W.map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  have hΔ₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ =
      ((W.Δ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
  have hc₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ =
      ((W.c₄ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₄, eq_intCast]
  have hmin' : IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
    rcases hmin with hmin | ⟨h5, h8⟩
    · refine cm8P2b_isMinimal_of_Δ h2 _ ?_
      rwa [hΔ₁, cm8P2b_two_pow_dvd_intCast_iff h2]
    · refine cm8P2b_isMinimal_of_c₄ h2 _ ?_ ?_
      · rwa [hc₁, cm8P2b_two_pow_dvd_intCast_iff h2]
      · rwa [hc₁, cm8P2b_two_pow_dvd_intCast_iff h2]
  refine cm8P2b_localPolynomial_eq_one h2 _
    (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))) ?_ hmin' ?_ ?_
  · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  · rw [hΔ₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.Δ hΔ
  · rw [hc₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.c₄ hc₄

/-- **The general statement.** The coefficients at the powers of `2` of the L-function of an
  elliptic curve over the rationals vanish as soon as the curve has a Weierstrass equation with
  integer coefficients whose discriminant and whose invariant `c₄` are even, and such that
  `2 ^ 12` does not divide the discriminant, or `2 ^ 5` divides `c₄` and `2 ^ 8` does not. -/
theorem cm8P2b_LFunction_two_pow_of_minimal (W : WeierstrassCurve ℤ) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (2 : ℤ) ∣ W.Δ) (hc₄ : (2 : ℤ) ∣ W.c₄)
    (hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄)) (j : ℕ) :
    (W.map (Int.castRingHom ℚ)).LFunction (2 ^ (j + 1)) = 0 := by
  have h := OMACME.LFunction_prime_pow (W.map (Int.castRingHom ℚ)) ⟨2, Nat.prime_two⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [cm8P2b_localPolynomial_two W hΔ0 hΔ hc₄ hmin, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

/-- The coefficients at the powers of `2` of the L-function of the curve `y ^ 2 = x ^ 3 + a x`
  over the rationals vanish when the integer `a` is not a multiple of `16`: the discriminant is
  `-64 a ^ 3` and the invariant `c₄` is `-48 a`. If `a` is odd, then `2 ^ 12` does not divide
  the discriminant; if `a` is even, then `2 ^ 5` divides `c₄` and `2 ^ 8` does not. This covers
  the eight curves `a = 1, -1, 2, -2, 4, -4, 8, -8`. -/
theorem cm8P2b_LFunction_two_pow (a : ℤ) (ha : ¬ (16 : ℤ) ∣ a) (j : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction (2 ^ (j + 1)) = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (dvd_zero 16)
  have hmap : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
      (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
    ext <;> simp
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have h := cm8P2b_LFunction_two_pow_of_minimal ⟨0, 0, 0, a, 0⟩
    (by rw [hΔ₀]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0))
    (by rw [hΔ₀]; exact Dvd.dvd.mul_right (by norm_num) _)
    (by rw [hc₀]; exact Dvd.dvd.mul_right (by norm_num) _)
    (by
      rw [hΔ₀, hc₀]
      by_cases ha2 : (2 : ℤ) ∣ a
      · right
        constructor <;> omega
      · left
        intro h12
        have h3 : (2 : ℤ) ∣ a ^ 3 := by
          generalize a ^ 3 = b at h12
          omega
        exact ha2 (Int.prime_two.dvd_of_dvd_pow h3)) j
  rwa [hmap] at h

end cm8P2b_Rationals

/- The three package theorems, and the curve of the first project again. -/

theorem LFunction_En4_two_pow (j : ℕ) : En4.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2b_LFunction_two_pow 4 (by norm_num) j
  rwa [Int.cast_ofNat] at h

theorem LFunction_E8_two_pow (j : ℕ) : E8.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2b_LFunction_two_pow (-8) (by norm_num) j
  rwa [Int.cast_neg, Int.cast_ofNat] at h

theorem LFunction_En8_two_pow (j : ℕ) : En8.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2b_LFunction_two_pow 8 (by norm_num) j
  rwa [Int.cast_ofNat] at h

/-- The statement `OMACM.LFunction_E4_two_pow` of the first project (curve `y ^ 2 = x ^ 3 - 4 x`)
  is also a special case of the general statement. -/
theorem cm8P2b_LFunction_E4_two_pow (j : ℕ) : OMACM.E4.LFunction (2 ^ (j + 1)) = 0 := by
  have h := cm8P2b_LFunction_two_pow (-4) (by norm_num) j
  rwa [Int.cast_neg, Int.cast_ofNat] at h

end OMACM8

end cm8P2b_piece

section cm8ThB_piece

namespace OMACM8



-- Work package ThB: the functional equation of the theta series of cmTw (conductor 32).
--
-- For x > 0 put theta(x) = sum over n of cmTw n * exp (-pi n x). On a pair (a, b) with a = 1 mod 4
-- and b even one has chi8Z (a ^ 2 + b ^ 2) = (-1) ^ (b / 2), so cmTw n is the sum of
-- (-1) ^ (b / 2) * a over the pairs with a ^ 2 + b ^ 2 = n (cm8ThB_cmTw_eq), and
--   theta(x) = [sum over a = 1 mod 4 of a * exp (-pi a ^ 2 x)]
--                * [sum over b even of (-1) ^ (b / 2) * exp (-pi b ^ 2 x)]
--            = 4 * oddKernel (1 / 4) (16 x) * cosKernel (1 / 2) (4 x)       (cm8ThB_hasSum_theta),
-- with the kernels of the Hurwitz zeta files of Mathlib. Their functional equations give
--   theta(1 / (8 x)) = 16 x ^ 2 * oddKernel (1 / 4) (8 x) * evenKernel (1 / 2) (2 x),
-- and the product of these two kernels is the double series
--   (1 / 4) * sum over a = 1 mod 4 and c odd of a * exp (-pi (a ^ 2 + c ^ 2) x / 2).
-- Regrouping (multiplication by 1 + i in the Gaussian integers): with a = u - v and c = u + v it is
--   (1 / 4) * sum over (u, v) with u - v = 1 mod 4 of (u - v) * exp (-pi (u ^ 2 + v ^ 2) x).
-- This series and the series of theta are both of the form
--   sum over the pairs p = (p1, p2) of integers of w p1 p2 * exp (-pi (p1 ^ 2 + p2 ^ 2) x)
-- with an integer weight w (cm8ThB_wF and cm8ThB_wG). Summing the terms over the four rotations
-- (a, b), (b, -a), (-a, -b), (-b, a) of a pair multiplies the sum by 4 (cm8ThB_hasSum_sym), and
-- the weights summed over the four rotations satisfy  rot wF = 2 * rot wG  pointwise (cm8ThB_rot,
-- sixteen cases modulo 4). Hence
--   oddKernel (1 / 4) (8 x) * evenKernel (1 / 2) (2 x) = theta(x) / 2     (cm8ThB_kernel_identity),
-- so that theta(1 / (8 x)) = 8 x ^ 2 * theta(x) (cm8ThB_theta_fe). The theorem
-- thetaTw_functional_equation is this identity with x = t / sqrt 8.
--
-- The names of all auxiliary declarations start with cm8ThB_.

-- Part 1: three one-variable theta series.

/-- The terms of the series `∑ a * exp (-π a² x)` over `a ≡ 1 (mod 4)`, extended by zero. -/
noncomputable def cm8ThB_termA (x : ℝ) (a : ℤ) : ℝ :=
  if a % 4 = 1 then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * x) else 0

/-- The terms of the series `∑ exp (-π c² x)` over the odd integers `c`, extended by zero. -/
noncomputable def cm8ThB_termB (x : ℝ) (c : ℤ) : ℝ :=
  if c % 2 = 1 then Real.exp (-Real.pi * (c : ℝ) ^ 2 * x) else 0

/-- The terms of the series `∑ (-1) ^ (b / 2) * exp (-π b² x)` over the even integers `b`,
extended by zero. -/
noncomputable def cm8ThB_termC (x : ℝ) (b : ℤ) : ℝ :=
  if b % 4 = 0 then Real.exp (-Real.pi * (b : ℝ) ^ 2 * x)
  else if b % 4 = 2 then -Real.exp (-Real.pi * (b : ℝ) ^ 2 * x) else 0

lemma cm8ThB_hasSum_termA {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termA x)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := OMACM.cmF_hasSum_theta1_odd hx
  have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termA x) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro a ha
    have h4 : ¬ a % 4 = 1 := fun h4 ↦ ha ⟨a / 4, by simp only; omega⟩
    simp only [cm8ThB_termA, if_neg h4]
  · simp only [Function.comp, cm8ThB_termA]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm8ThB_hasSum_termB {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termB x)
      (HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := HurwitzZeta.hasSum_int_evenKernel (1 / 2) (t := 4 * x) (by positivity)
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termB x) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro c hc
    have h2 : ¬ c % 2 = 1 := fun h2 ↦ hc ⟨c / 2, by simp only; omega⟩
    simp only [cm8ThB_termB, if_neg h2]
  · simp only [Function.comp, cm8ThB_termB]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm8ThB_hasSum_termC {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termC x)
      (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := OMACM2.cm2G_hasSum_cos (x := 4 * x) (by positivity)
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termC x) ?_).mp (h.congr_fun fun m ↦ ?_)
  · intro b hb
    have h0 : ¬ b % 4 = 0 := fun h0 ↦ hb ⟨b / 2, by simp only; omega⟩
    have h2 : ¬ b % 4 = 2 := fun h2 ↦ hb ⟨b / 2, by simp only; omega⟩
    simp only [cm8ThB_termC, if_neg h0, if_neg h2]
  · simp only [Function.comp, cm8ThB_termC]
    have e : -Real.pi * (((2 * m : ℤ)) : ℝ) ^ 2 * x = -Real.pi * (m : ℝ) ^ 2 * (4 * x) := by
      push_cast
      ring
    rw [e]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos (by omega), one_mul]
    · rw [if_neg hm, if_neg (by omega), if_pos (by omega)]
      ring

-- Part 2: weighted theta series over pairs of integers.

/-- The weight of the pair `(u, v)` in the regrouped double series. -/
def cm8ThB_wF (u v : ℤ) : ℤ := if (u - v) % 4 = 1 then u - v else 0

/-- The weight of the pair `(a, b)` in the theta series of `cmTw`. -/
def cm8ThB_wG (a b : ℤ) : ℤ :=
  if a % 4 = 1 then (if b % 4 = 0 then a else if b % 4 = 2 then -a else 0) else 0

/-- The terms of the theta series with weight `w` over the pairs of integers. -/
noncomputable def cm8ThB_f (w : ℤ → ℤ → ℤ) (x : ℝ) (p : ℤ × ℤ) : ℝ :=
  (w p.1 p.2 : ℝ) * Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x)

lemma cm8ThB_termG_eq (x : ℝ) (a b : ℤ) :
    cm8ThB_termA x a * cm8ThB_termC x b =
      (cm8ThB_wG a b : ℝ) * Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x) := by
  have hexp : Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x) =
      Real.exp (-Real.pi * (a : ℝ) ^ 2 * x) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  unfold cm8ThB_termA cm8ThB_termC cm8ThB_wG
  split_ifs <;> push_cast <;> ring

lemma cm8ThB_termF_eq (y : ℝ) (u v : ℤ) :
    cm8ThB_termA y (u - v) * cm8ThB_termB y (u + v) =
      (cm8ThB_wF u v : ℝ) * Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (2 * y)) := by
  have hexp : Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (2 * y)) =
      Real.exp (-Real.pi * (((u - v : ℤ)) : ℝ) ^ 2 * y) *
        Real.exp (-Real.pi * (((u + v : ℤ)) : ℝ) ^ 2 * y) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  unfold cm8ThB_termA cm8ThB_termB cm8ThB_wF
  by_cases h : (u - v) % 4 = 1
  · rw [if_pos h, if_pos (by omega), if_pos h]
    ring
  · rw [if_neg h, if_neg h]
    push_cast
    ring

lemma cm8ThB_hasSum_G {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_f cm8ThB_wG x)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
        HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := (cm8ThB_hasSum_termA hx).mul (cm8ThB_hasSum_termC hx)
    (summable_mul_of_summable_norm (cm8ThB_hasSum_termA hx).summable.norm
      (cm8ThB_hasSum_termC hx).summable.norm)
  refine h.congr_fun fun p ↦ ?_
  exact (cm8ThB_termG_eq x p.1 p.2).symm

lemma cm8ThB_hasSum_F {y : ℝ} (hy : 0 < y) :
    HasSum (cm8ThB_f cm8ThB_wF (2 * y))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * y) *
        HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y)) := by
  have h := (cm8ThB_hasSum_termA hy).mul (cm8ThB_hasSum_termB hy)
    (summable_mul_of_summable_norm (cm8ThB_hasSum_termA hy).summable.norm
      (cm8ThB_hasSum_termB hy).summable.norm)
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (p.1 - p.2, p.1 + p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    refine Prod.ext ?_ ?_ <;> omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun p ↦ ?_
    exact (cm8ThB_termF_eq y p.1 p.2).symm
  · intro p hp
    by_cases h1 : p.1 % 4 = 1
    · by_cases h2 : p.2 % 2 = 1
      · exact absurd ⟨((p.1 + p.2) / 2, (p.2 - p.1) / 2),
          Prod.ext (by simp only; omega) (by simp only; omega)⟩ hp
      · simp only [cm8ThB_termB, if_neg h2, mul_zero]
    · simp only [cm8ThB_termA, if_neg h1, zero_mul]

-- Part 3: the four rotations of the plane and the regrouping identity.

/-- The rotation `(a, b) ↦ (b, -a)` of the pairs of integers (multiplication by `-i`). -/
def cm8ThB_rotEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := Prod.ext (neg_neg p.1) rfl
  right_inv p := Prod.ext rfl (neg_neg p.2)

lemma cm8ThB_hasSum_sym {f : ℤ × ℤ → ℝ} {S : ℝ} (h : HasSum f S) :
    HasSum (fun p : ℤ × ℤ ↦ f p + f (p.2, -p.1) + f (-p.1, -p.2) + f (-p.2, p.1))
      (4 * S) := by
  have h1 : HasSum (fun p : ℤ × ℤ ↦ f (p.2, -p.1)) S :=
    (cm8ThB_rotEquiv.hasSum_iff (f := f)).mpr h
  have h2 : HasSum (fun p : ℤ × ℤ ↦ f (-p.1, -p.2)) S :=
    (cm8ThB_rotEquiv.hasSum_iff (f := fun p : ℤ × ℤ ↦ f (p.2, -p.1))).mpr h1
  have h3 : HasSum (fun p : ℤ × ℤ ↦ f (-p.2, p.1)) S :=
    (cm8ThB_rotEquiv.symm.hasSum_iff (f := f)).mpr h
  have h4 := ((h.add h1).add h2).add h3
  rw [show S + S + S + S = 4 * S by ring] at h4
  exact h4

lemma cm8ThB_sym_eq (w : ℤ → ℤ → ℤ) (x : ℝ) (p : ℤ × ℤ) :
    cm8ThB_f w x p + cm8ThB_f w x (p.2, -p.1) + cm8ThB_f w x (-p.1, -p.2) +
        cm8ThB_f w x (-p.2, p.1) =
      ((w p.1 p.2 + w p.2 (-p.1) + w (-p.1) (-p.2) + w (-p.2) p.1 : ℤ) : ℝ) *
        Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x) := by
  have e1 : -Real.pi * ((p.2 : ℝ) ^ 2 + (((-p.1 : ℤ)) : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  have e2 : -Real.pi * ((((-p.1 : ℤ)) : ℝ) ^ 2 + (((-p.2 : ℤ)) : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  have e3 : -Real.pi * ((((-p.2 : ℤ)) : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  simp only [cm8ThB_f]
  rw [e1, e2, e3]
  push_cast
  ring

/-- The regrouping identity on the weights: the sum over the four rotations. -/
lemma cm8ThB_rot (a b : ℤ) :
    cm8ThB_wF a b + cm8ThB_wF b (-a) + cm8ThB_wF (-a) (-b) + cm8ThB_wF (-b) a =
      2 * (cm8ThB_wG a b + cm8ThB_wG b (-a) + cm8ThB_wG (-a) (-b) + cm8ThB_wG (-b) a) := by
  unfold cm8ThB_wF cm8ThB_wG
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> omega

/-- The regrouping identity for the kernels. -/
lemma cm8ThB_kernel_identity {y : ℝ} (hy : 0 < y) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * y) *
        HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) =
      2 * (HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * (2 * y)) *
        HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * (2 * y))) := by
  have hF := cm8ThB_hasSum_sym (cm8ThB_hasSum_F hy)
  have hG := (cm8ThB_hasSum_sym (cm8ThB_hasSum_G (x := 2 * y) (by positivity))).mul_left 2
  have h := hF.unique (hG.congr_fun fun p ↦ by
    rw [cm8ThB_sym_eq, cm8ThB_sym_eq, cm8ThB_rot p.1 p.2]
    push_cast
    ring)
  linarith

-- Part 4: the theta series of `cmTw`.

lemma cm8ThB_chi8Z_eq {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ OMACM.cmF_fiber n) :
    chi8Z n * v.1 = cm8ThB_wG v.1 v.2 := by
  rw [OMACM.cmF_mem_fiber] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.1 = 4 * k + 1 := ⟨v.1 / 4, by omega⟩
  unfold chi8Z cm8ThB_wG
  rw [if_pos h2]
  by_cases hb : v.2 % 4 = 0
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, v.2 = 4 * m := ⟨v.2 / 4, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (n : ℤ) = 8 * N + 1 :=
      ⟨2 * k ^ 2 + k + 2 * m ^ 2, by rw [← h1, hk, hm]; ring⟩
    rw [if_pos hb, if_pos (by omega)]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, v.2 = 4 * m + 2 := ⟨v.2 / 4, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (n : ℤ) = 8 * N + 5 :=
      ⟨2 * k ^ 2 + k + 2 * m ^ 2 + 2 * m, by rw [← h1, hk, hm]; ring⟩
    rw [if_neg hb, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    ring

lemma cm8ThB_cmTw_eq (n : ℕ) : cmTw n = ∑ v ∈ OMACM.cmF_fiber n, cm8ThB_wG v.1 v.2 := by
  unfold cmTw
  rw [OMACM.cmF_coeff_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv ↦ cm8ThB_chi8Z_eq hv

/-- The value of the theta series of `cmTw` in terms of the kernels. -/
noncomputable def cm8ThB_theta (x : ℝ) : ℝ :=
  4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
    HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)

/-- The theta series of `cmTw` is a product of two one-variable theta series. -/
lemma cm8ThB_hasSum_theta {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (cmTw n : ℝ) * Real.exp (-Real.pi * n * x)) (cm8ThB_theta x) := by
  have h := (cm8ThB_hasSum_G hx).tsum_fiberwise (fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (cm8ThB_f cm8ThB_wG x)]
  rw [tsum_eq_sum (s := OMACM.cmF_fiber n)]
  · rw [cm8ThB_cmTw_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' := OMACM.cmF_mem_fiber.mp hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv'.1
      rw [← h2]
      rfl
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv'.1]
      exact Int.toNat_natCast n
  · intro v hv
    rw [OMACM.cmF_mem_fiber] at hv
    by_cases hmem : v ∈ (fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n}
    · rw [Set.indicator_of_mem hmem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have hsum : v.1 ^ 2 + v.2 ^ 2 = n := by
        have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
        omega
      have hw : cm8ThB_wG v.1 v.2 = 0 := by
        unfold cm8ThB_wG
        by_cases h1 : v.1 % 4 = 1
        · have h2 : ¬ v.2 % 2 = 0 := fun h2 ↦ hv ⟨hsum, h1, h2⟩
          rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg h1]
      simp only [cm8ThB_f, hw, Int.cast_zero, zero_mul]
    · rw [Set.indicator_of_notMem hmem]

-- Part 5: the functional equation.

lemma cm8ThB_theta_fe {x : ℝ} (hx : 0 < x) :
    cm8ThB_theta (1 / (8 * x)) = 8 * x ^ 2 * cm8ThB_theta x := by
  unfold cm8ThB_theta
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = 2 * x :=
    ⟨Real.sqrt (2 * x), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hx2 : x = w ^ 2 / 2 := by linarith
  have e1 : HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * (1 / (8 * x))) =
      w ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * x) := by
    have h := OMACM2.cm2G_oddKernel_quarter_fe (v := 2 / w) (by positivity)
    rw [show (2 / w) ^ 2 = 16 * (1 / (8 * x)) by rw [hx2]; field_simp; ring,
      show (4 / (2 / w)) ^ 2 = 8 * x by rw [hx2]; field_simp; ring] at h
    rw [h]
    field_simp
    norm_num
  have e2 : HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * (1 / (8 * x))) =
      w * HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * x) := by
    have h := OMACM2.cm2G_evenKernel_half_fe hw
    rw [show (1 / w) ^ 2 = 4 * (1 / (8 * x)) by rw [hx2]; field_simp; ring, hw2] at h
    rw [h]
    field_simp
  have e3 := cm8ThB_kernel_identity (y := x / 2) (by positivity)
  rw [show 16 * (x / 2) = 8 * x by ring, show 4 * (x / 2) = 2 * x by ring,
    show 16 * (2 * (x / 2)) = 16 * x by ring, show 4 * (2 * (x / 2)) = 4 * x by ring] at e3
  have hw4 : w ^ 4 = 4 * x ^ 2 := by
    rw [hx2]
    ring
  rw [e1, e2]
  linear_combination (4 * w ^ 4) * e3 +
    (8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
      HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) * hw4

theorem thetaTw_functional_equation {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n / t)) =
      t ^ 2 * ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n * t) := by
  have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 8 = s at hs hs2 ⊢
  have hx : 0 < t / s := by positivity
  have h1 := (cm8ThB_hasSum_theta (x := 1 / (8 * (t / s))) (by positivity)).tsum_eq
  have h2 := (cm8ThB_hasSum_theta hx).tsum_eq
  have h3 : (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / s) * n / t)) =
      ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-Real.pi * n * (1 / (8 * (t / s)))) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    have e : 8 * (t / s) = s * t := by
      rw [← mul_div_assoc, div_eq_iff hs.ne']
      linear_combination (-t) * hs2
    rw [e]
    field_simp
  have h4 : (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / s) * n * t)) =
      ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-Real.pi * n * (t / s)) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    field_simp
  rw [h3, h4, h1, h2, cm8ThB_theta_fe hx]
  have h5 : 8 * (t / s) ^ 2 = t ^ 2 := by
    rw [div_pow, hs2]
    field_simp
  rw [h5]

end OMACM8

end cm8ThB_piece

section cm8ThD_piece

namespace OMACM8



-- Work package ThD: the functional equation of the theta series of cm2Tw, with sign +1.
--
-- Put q = exp (-pi t / 8). The library (file cm2G of the curve y^2 = x^3 - 2x) writes the theta
-- series of cm2Coeff, a sum over the pairs (a, b) with a = 1 mod 4 and b even, as T1 + T2 with
--   T1(t) = A(t) * C(t) = 4 * oddKernel (1 / 4) (2 t) * cosKernel (1 / 2) (2 t),
--           the contribution of the pairs with b = 0 mod 4,
--   T2(t) = E(t) * D(t) = evenKernel (1 / 4) (2 t) * (-16 * oddKernel (1 / 4) (8 t)),
--           the contribution of the pairs with b = 2 mod 4.
-- If a = 1 mod 4 and n = a ^ 2 + b ^ 2, then n = 1 mod 8 when b = 0 mod 4 and n = 5 mod 8 when
-- b = 2 mod 4, so that chi8Z n = 1 on the first family and chi8Z n = -1 on the second one: the
-- theta series of cm2Tw is T1 - T2. The functional equations of the kernels give
--   T1(1 / t) = -t ^ 2 * T2(t)   and   T2(1 / t) = -t ^ 2 * T1(t),
-- whence (T1 - T2)(1 / t) = t ^ 2 * (T1 - T2)(t).
--
-- Main result: theta2Tw_functional_equation.
-- The names of all auxiliary declarations start with cm8ThD_.

-- Part 1: the value of the character on the fibers.

/-- On a pair `(a, b)` with `a ≡ 1 (mod 4)`, `b` even and `a ^ 2 + b ^ 2 = n`, the residue of `n`
modulo 8 is determined by the residue of `b` modulo 4. -/
lemma cm8ThD_mod_eight {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = n) (ha : a % 4 = 1)
    (hb : b % 2 = 0) : (b % 4 = 0 ∧ n % 8 = 1) ∨ (b % 4 = 2 ∧ n % 8 = 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 2) with h0 | h2
  · left
    refine ⟨h0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, b = 4 * m := ⟨b / 4, by omega⟩
    have e : (n : ℤ) = 8 * (2 * k ^ 2 + k + 2 * m ^ 2) + 1 := by
      rw [← h]
      ring
    omega
  · right
    refine ⟨h2, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, b = 4 * m + 2 := ⟨b / 4, by omega⟩
    have e : (n : ℤ) = 8 * (2 * k ^ 2 + k + 2 * m ^ 2 + 2 * m) + 5 := by
      rw [← h]
      ring
    omega

/-- The value of the character on a pair with `b ≡ 0 (mod 4)`. -/
lemma cm8ThD_chi8Z_of_mod_four_zero {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = n) (ha : a % 4 = 1)
    (hb : b % 4 = 0) : chi8Z n = 1 := by
  rcases cm8ThD_mod_eight h ha (by omega) with ⟨-, h1⟩ | ⟨h2, -⟩
  · unfold chi8Z
    rw [if_pos (Or.inl h1)]
  · omega

/-- The value of the character on a pair with `b ≡ 2 (mod 4)`. -/
lemma cm8ThD_chi8Z_of_mod_four_two {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = n) (ha : a % 4 = 1)
    (hb : b % 4 = 2) : chi8Z n = -1 := by
  rcases cm8ThD_mod_eight h ha (by omega) with ⟨h0, -⟩ | ⟨-, h5⟩
  · omega
  · unfold chi8Z
    rw [if_neg (by omega), if_pos (Or.inr h5)]

-- Part 2: the twisted theta series as a difference of two products.

/-- The first product: the contribution of the pairs `(a, b)` with `b ≡ 0 (mod 4)`. -/
noncomputable def cm8ThD_T1 (t : ℝ) : ℝ :=
  4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
    HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * t)

/-- The second product: the contribution of the pairs `(a, b)` with `b ≡ 2 (mod 4)`. -/
noncomputable def cm8ThD_T2 (t : ℝ) : ℝ :=
  HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) *
    (-16 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t))

/-- The series `D` has no term at the integers `b ≡ 0 (mod 4)`. -/
lemma cm8ThD_termD_eq_zero (t : ℝ) {b : ℤ} (hb : b % 4 = 0) : OMACM2.cm2G_termD t b = 0 := by
  unfold OMACM2.cm2G_termD
  rw [if_neg (by omega), if_neg (by omega)]

/-- The series `C` has no term at the integers `b ≡ 2 (mod 4)`. -/
lemma cm8ThD_termC_eq_zero (t : ℝ) {b : ℤ} (hb : b % 4 = 2) : OMACM2.cm2G_termC t b = 0 := by
  unfold OMACM2.cm2G_termC
  rw [if_neg (by omega), if_neg (by omega)]

/-- The term of the pair `(a, b)` in the difference of the two products is the twisted weight
times the exponential: the twist changes the sign of the terms of the second product. -/
lemma cm8ThD_term_eq (t : ℝ) {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = n) (ha : a % 4 = 1)
    (hb : b % 2 = 0) :
    OMACM2.cm2G_termA t a * OMACM2.cm2G_termC t b -
        OMACM2.cm2G_termE t a * OMACM2.cm2G_termD t b =
      ((chi8Z n * OMACM2.cm2Weight a b : ℤ) : ℝ) *
        Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * t / 8) := by
  have key := OMACM2.cm2G_term_eq t ha hb
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 2) with h0 | h2
  · rw [cm8ThD_chi8Z_of_mod_four_zero h ha h0, one_mul, ← key, cm8ThD_termD_eq_zero t h0]
    ring
  · rw [cm8ThD_chi8Z_of_mod_four_two h ha h2, neg_one_mul, Int.cast_neg, neg_mul, ← key,
      cm8ThD_termC_eq_zero t h2]
    ring

/-- The pairs that do not satisfy the congruence conditions do not contribute. -/
lemma cm8ThD_term_zero (t : ℝ) {a b : ℤ} (h : ¬ (a % 4 = 1 ∧ b % 2 = 0)) :
    OMACM2.cm2G_termA t a * OMACM2.cm2G_termC t b -
      OMACM2.cm2G_termE t a * OMACM2.cm2G_termD t b = 0 := by
  unfold OMACM2.cm2G_termA OMACM2.cm2G_termC OMACM2.cm2G_termE OMACM2.cm2G_termD
  by_cases ha : a % 4 = 1
  · have hb : ¬ b % 2 = 0 := fun hb ↦ h ⟨ha, hb⟩
    rw [if_neg (by omega : ¬ b % 8 = 0), if_neg (by omega : ¬ b % 8 = 4),
      if_neg (by omega : ¬ b % 8 = 2), if_neg (by omega : ¬ b % 8 = 6)]
    ring
  · rw [if_neg ha, if_neg ha]
    ring

lemma cm8ThD_hasSum_prod {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦
        OMACM2.cm2G_termA t x.1 * OMACM2.cm2G_termC t x.2 -
          OMACM2.cm2G_termE t x.1 * OMACM2.cm2G_termD t x.2)
      (cm8ThD_T1 t - cm8ThD_T2 t) := by
  unfold cm8ThD_T1 cm8ThD_T2
  exact ((OMACM2.cm2G_hasSum_termA ht).mul (OMACM2.cm2G_hasSum_termC ht)
    (summable_mul_of_summable_norm (OMACM2.cm2G_hasSum_termA ht).summable.norm
      (OMACM2.cm2G_hasSum_termC ht).summable.norm)).sub
    ((OMACM2.cm2G_hasSum_termE ht).mul (OMACM2.cm2G_hasSum_termD ht)
      (summable_mul_of_summable_norm (OMACM2.cm2G_hasSum_termE ht).summable.norm
        (OMACM2.cm2G_hasSum_termD ht).summable.norm))

/-- The twisted theta series is the difference of the two products of one-variable theta
series. -/
lemma cm8ThD_hasSum_theta {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (cm2Tw n : ℝ) * Real.exp (-Real.pi * n * t / 8))
      (cm8ThD_T1 t - cm8ThD_T2 t) := by
  have h := (cm8ThD_hasSum_prod ht).tsum_fiberwise (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n})
    (fun x : ℤ × ℤ ↦
      OMACM2.cm2G_termA t x.1 * OMACM2.cm2G_termC t x.2 -
        OMACM2.cm2G_termE t x.1 * OMACM2.cm2G_termD t x.2)]
  rw [tsum_eq_sum (s := OMACM2.cm2G_fiber n)]
  · rw [cm2Tw, OMACM2.cm2G_coeff_eq, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [OMACM2.cm2G_mem_fiber] at hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv.1
      rw [← h2]
      exact (cm8ThD_term_eq t hv.1 hv.2.1 hv.2.2).symm
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv.1]
      exact Int.toNat_natCast n
  · intro v hv
    rw [OMACM2.cm2G_mem_fiber] at hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · rw [Set.indicator_of_mem hmem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have hsum : v.1 ^ 2 + v.2 ^ 2 = n := by
        have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
        omega
      exact cm8ThD_term_zero t fun h ↦ hv ⟨hsum, h.1, h.2⟩
    · rw [Set.indicator_of_notMem hmem]

theorem cm8ThD_summable_theta {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ (cm2Tw n : ℝ) * Real.exp (-Real.pi * n * t / 8) :=
  (cm8ThD_hasSum_theta ht).summable

-- Part 3: the functional equation.

/-- The inversion `t ↦ 1 / t` sends the first product to the second one, with the factor
`-t ^ 2`. -/
lemma cm8ThD_T1_inv {t : ℝ} (ht : 0 < t) : cm8ThD_T1 (1 / t) = -(t ^ 2 * cm8ThD_T2 t) := by
  unfold cm8ThD_T1 cm8ThD_T2
  obtain ⟨u, hu, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ^ 2 = t / 2 :=
    ⟨Real.sqrt (t / 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have ht2 : t = 2 * u ^ 2 := by linarith
  -- the odd kernel at 2 / t
  have e1 : HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      8 * u ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * t) := by
    have h := OMACM2.cm2G_oddKernel_quarter_fe (v := 1 / u) (by positivity)
    rw [show (1 / u) ^ 2 = 2 * (1 / t) by rw [ht2]; field_simp,
      show (4 / (1 / u)) ^ 2 = 8 * t by rw [ht2]; field_simp; ring] at h
    rw [h]
    field_simp
  -- the cosine kernel at 2 / t
  have e2 : HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      2 * u * HurwitzZeta.evenKernel ((1 / 4 : ℝ) : UnitAddCircle) (2 * t) := by
    have h := OMACM2.cm2G_evenKernel_half_fe hu
    rw [show (1 / u) ^ 2 = 2 * (1 / t) by rw [ht2]; field_simp, hu2,
      OMACM2.cm2G_evenKernel_half ht] at h
    rw [show HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t)) =
      u * (1 / u * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * (1 / t))) by
        field_simp, ← h]
    ring
  rw [e1, e2, ht2]
  ring

/-- The inversion `t ↦ 1 / t` sends the second product to the first one, with the factor
`-t ^ 2`: this is the previous lemma at `1 / t`. -/
lemma cm8ThD_T2_inv {t : ℝ} (ht : 0 < t) : cm8ThD_T2 (1 / t) = -(t ^ 2 * cm8ThD_T1 t) := by
  have h := cm8ThD_T1_inv (t := 1 / t) (by positivity)
  rw [one_div_one_div] at h
  rw [h]
  field_simp

/-- The functional equation of the difference of the two products. -/
lemma cm8ThD_kernel_fe {t : ℝ} (ht : 0 < t) :
    cm8ThD_T1 (1 / t) - cm8ThD_T2 (1 / t) = t ^ 2 * (cm8ThD_T1 t - cm8ThD_T2 t) := by
  rw [cm8ThD_T1_inv ht, cm8ThD_T2_inv ht]
  ring

theorem theta2Tw_functional_equation {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n / t)) =
      t ^ 2 * ∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n * t) := by
  have h1 := (cm8ThD_hasSum_theta (t := 1 / t) (by positivity)).tsum_eq
  have h2 := (cm8ThD_hasSum_theta ht).tsum_eq
  have h3 : (∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n / t)) =
      ∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-Real.pi * n * (1 / t) / 8) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    field_simp
  have h4 : (∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n * t)) =
      ∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-Real.pi * n * t / 8) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    ring
  rw [h3, h4, h1, h2]
  exact cm8ThD_kernel_fe ht

end OMACM8

end cm8ThD_piece

section cm8HE_piece

namespace OMACM8

-- Package HE: Hecke's argument for an even functional equation, with a numerical criterion for
-- the non-vanishing at `s = 1`. Write `g t = ∑ c n * exp (-κ n t)` for `t > 0`, where `κ > 0`.
-- The Mellin transform `Λ` of `g` is entire because of the functional equation
-- `g (1 / t) = t ^ 2 * g t` (`OMACM.cmG_mellin_entire_of_fe`), and it equals
-- `Γ(s) κ ^ (-s) * ∑ c n / n ^ s` wherever the Dirichlet series converges absolutely (termwise
-- integration). At `s = 1` the functional equation gives `Λ 1 = ∫_0^∞ g = 2 * ∫_1^∞ g`
-- (`OMACM2.cm2H_integral_Ioi_eq_two_mul`), and integrating term by term over `(1, ∞)` gives
-- `Λ 1 = 2 / κ * ∑ c n * exp (-κ n) / n`.
-- All names are fully qualified: no namespace is opened and nothing is defined.

/-- The bound `|c n| ≤ 3 * n` forces `c 0 = 0`. -/
lemma cm8HE_c_zero {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) : c 0 = 0 := by
  have h0 : |c 0| ≤ 0 := by
    have h := hbound 0
    rwa [Nat.cast_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

/-- A summable majorant for the terms of the theta series on `[a, ∞)`, `a > 0`. -/
lemma cm8HE_summable_major {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    Summable fun n : ℕ => 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by
  have h : 0 < κ * a := mul_pos hκ ha
  exact (Real.summable_pow_mul_exp_neg_nat_mul 1 h).mul_left 3

/-- Termwise bound for `t ≥ a`. -/
lemma cm8HE_norm_term_le {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    {a t : ℝ} (hat : a ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-κ * n * t)‖ ≤ 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-κ * n * t) ≤ Real.exp (-(κ * a) * n) := by
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg (mul_nonneg hκ.le h0) (sub_nonneg.mpr hat)]
  calc |c n| * Real.exp (-κ * n * t)
      ≤ (3 * n) * Real.exp (-(κ * a) * n) := by
        gcongr
        exact hbound n
    _ = 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by ring

/-- The theta series converges for every `t > 0`. -/
lemma cm8HE_summable_theta {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => c n * Real.exp (-κ * n * t) :=
  Summable.of_norm_bounded (cm8HE_summable_major hκ ht) (cm8HE_norm_term_le hκ hbound le_rfl)

/-- The theta series is continuous on the positive reals (Weierstrass test on `(x / 2, ∞)`). -/
lemma cm8HE_continuousOn_theta {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hmem : Set.Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (by linarith)
  have hc : ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t))
      (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (cm8HE_summable_major hκ (half_pos hx0)) ?_
    · fun_prop
    · intro n t ht
      exact cm8HE_norm_term_le hκ hbound (le_of_lt ht) n
  exact (hc.continuousAt hmem).continuousWithinAt

/-- Termwise bound for `t ≥ 1`, exhibiting the exponential decay in `t`: for `n ≥ 1` and
`t ≥ 1` one has `n / 2 + t / 2 ≤ n * t`, and the term with `n = 0` vanishes. -/
lemma cm8HE_norm_term_le_exp {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-κ * n * t)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * (1 / 2)) * n)) * Real.exp (-(κ / 2) * t) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : |c 0| = 0 := abs_eq_zero.mpr (cm8HE_c_zero hbound)
    simp [h1]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-κ * n * t) ≤
        Real.exp (-(κ * (1 / 2)) * n) * Real.exp (-(κ / 2) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have key : (n : ℝ) / 2 + t / 2 ≤ n * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key hκ.le]
    calc |c n| * Real.exp (-κ * n * t)
        ≤ (3 * n) * (Real.exp (-(κ * (1 / 2)) * n) * Real.exp (-(κ / 2) * t)) := by
          gcongr
          exact hbound n
      _ = _ := by ring

/-- Exponential decay of the theta series at infinity. -/
lemma cm8HE_theta_bound {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖∑' n : ℕ, c n * Real.exp (-κ * n * t)‖ ≤ C * Real.exp (-(κ / 2) * t) := by
  refine ⟨∑' n : ℕ, 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * (1 / 2)) * n)), fun t ht => ?_⟩
  have hs := (cm8HE_summable_major (a := 1 / 2) hκ (by norm_num)).hasSum.mul_right
    (Real.exp (-(κ / 2) * t))
  exact tsum_of_norm_bounded hs (cm8HE_norm_term_le_exp hκ hbound ht)

/-- The theta series decays faster than any power at infinity. -/
lemma cm8HE_theta_isBigO {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
      (fun t : ℝ => t ^ r) := by
  obtain ⟨C, hC⟩ := cm8HE_theta_bound hκ hbound
  have h1 : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
      (fun t : ℝ => Real.exp (-(κ / 2) * t)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC t ht
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hκ) r).isBigO

/-- The functional equation `θ (1 / x) = x ^ 2 * θ x`. -/
lemma cm8HE_theta_fe {c : ℕ → ℝ} {κ : ℝ}
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, c n * Real.exp (-κ * n * (1 / x))) =
      x ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * x) := by
  rw [← hFE x hx]
  refine tsum_congr fun n => ?_
  rw [mul_one_div]

/-- The Mellin transform of the theta series is entire and everywhere convergent. -/
lemma cm8HE_mellin_theta_entire {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) :
    Differentiable ℂ
        (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))) ∧
      ∀ s : ℂ, MellinConvergent
        (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s :=
  OMACM.cmG_mellin_entire_of_fe
    (F := fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (cm8HE_continuousOn_theta hκ hbound))
    (fun x hx => by rw [cm8HE_theta_fe hFE hx, Real.rpow_two, Complex.ofReal_mul])
    (cm8HE_theta_isBigO hκ hbound)

/-- For `Re s > 0` and an absolutely convergent Dirichlet series, the Mellin transform of the
theta series is the Dirichlet series times `Γ(s) κ ^ (-s)` (termwise integration). -/
lemma cm8HE_mellin_theta_eq {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hc0 : c 0 = 0)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s =
      Complex.Gamma s * (κ : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  -- the Mellin transform as a sum
  have hmel : HasSum (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((κ * n : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin (a := fun n : ℕ => (c n : ℂ)) (p := fun n : ℕ => κ * n)
      (fun n => ?_) hs (fun t ht => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · left
        simp [hc0]
      · right
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
    · have h := Complex.hasSum_ofReal.mpr
        (cm8HE_summable_theta hκ hbound (Set.mem_Ioi.mp ht)).hasSum
      have hfun : (fun n : ℕ => ((c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) =
          fun n : ℕ => (c n : ℂ) * ((Real.exp (-(κ * n) * t) : ℝ) : ℂ) := by
        funext n
        rw [Complex.ofReal_mul]
        congr 3
        ring
      rw [hfun] at h
      exact h
    · have h2 := hsum.norm.mul_left (κ ^ (-s.re))
      refine h2.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hc0]
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn0 _
        have h2 : (0 : ℝ) < κ ^ s.re := Real.rpow_pos_of_pos hκ _
        rw [if_neg hn.ne', Real.mul_rpow hκ.le (Nat.cast_nonneg n), Real.rpow_neg hκ.le]
        field_simp
  -- the Dirichlet series
  have hL : HasSum (fun n : ℕ => Complex.Gamma s * (κ : ℂ) ^ (-s) *
      LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n)
      (Complex.Gamma s * (κ : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s) :=
    hsum.hasSum.mul_left _
  have hfun : (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((κ * n : ℝ) : ℂ) ^ s) =
      fun n : ℕ => Complex.Gamma s * (κ : ℂ) ^ (-s) *
        LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 : ((n : ℕ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      have h2 : (κ : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hκc h.1
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hκ.le (Nat.cast_nonneg n), Complex.cpow_neg,
        Complex.ofReal_natCast]
      field_simp
  rw [hfun] at hmel
  exact hmel.unique hL

/-- The integral of a single exponential over `(1, ∞)`. -/
lemma cm8HE_integral_exp {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) = Real.exp (-κ * n) / (κ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : -κ * n < 0 := by
    have := mul_pos hκ hn0
    linarith
  rw [integral_exp_mul_Ioi ha 1, mul_one, neg_mul, neg_div_neg_eq]

/-- Each term of the series is integrable on `(1, ∞)`. -/
lemma cm8HE_integrable_term {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => c n * Real.exp (-κ * n * t))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun t : ℝ => c 0 * Real.exp (-κ * ((0 : ℕ) : ℝ) * t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t
      rw [cm8HE_c_zero hbound, zero_mul]
    rw [e]
    exact MeasureTheory.integrable_zero ℝ ℝ _
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (exp_neg_integrableOn_Ioi 1 (mul_pos hκ hn0)).const_mul (c n)
    simp only [neg_mul] at h ⊢
    exact h

/-- The integral of the norm of a term. -/
lemma cm8HE_integral_norm_term (c : ℕ → ℝ) (κ : ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ =
      |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  show ‖c n * Real.exp (-κ * n * t)‖ = |c n| * Real.exp (-κ * n * t)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- A geometric majorant for the integrals of the norms of the terms. -/
lemma cm8HE_abs_mul_integral_le {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) ≤ 3 / κ * Real.exp (-κ * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : |c 0| = 0 := abs_eq_zero.mpr (cm8HE_c_zero hbound)
    rw [h0, zero_mul]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [cm8HE_integral_exp hκ hn]
    calc |c n| * (Real.exp (-κ * n) / (κ * n))
        ≤ (3 * n) * (Real.exp (-κ * n) / (κ * n)) :=
          mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ = 3 / κ * Real.exp (-κ * n) := by
          field_simp

/-- The series of the integrals of the norms of the terms converges. -/
lemma cm8HE_summable_abs {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    Summable fun n : ℕ => |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) := by
  have hmajor : Summable fun n : ℕ => 3 / κ * Real.exp (-κ * n) := by
    have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 0 hκ).mul_left (3 / κ)
    simp only [pow_zero, one_mul] at h2
    exact h2
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le))
    (cm8HE_abs_mul_integral_le hκ hbound) hmajor

/-- **Termwise integration of the theta series over `(1, ∞)`.** -/
lemma cm8HE_integral_theta_eq_tsum {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    (∫ t in Set.Ioi (1 : ℝ), ∑' n : ℕ, c n * Real.exp (-κ * n * t)) =
      1 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n := by
  have hsum : Summable fun n : ℕ =>
      ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ := by
    simp only [cm8HE_integral_norm_term]
    exact cm8HE_summable_abs hκ hbound
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (cm8HE_integrable_term hκ hbound) hsum
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cm8HE_c_zero hbound]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [MeasureTheory.integral_const_mul, cm8HE_integral_exp hκ hn]
    field_simp

/-- The Mellin transform of the theta series at `s = 1` is `2 / κ * ∑ c n * exp (-κ n) / n`. -/
lemma cm8HE_mellin_theta_one {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 =
      ((2 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n : ℝ) : ℂ) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) (Set.Ioi 0) := by
    have h := (cm8HE_mellin_theta_entire hκ hbound hFE).2 1
    unfold MellinConvergent at h
    simp only [sub_self, Complex.cpow_zero, one_smul] at h
    exact h
  have hintR : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi 0) := by
    have h := hint.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  have hmel :
      mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 =
        ((∫ t in Set.Ioi 0, ∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ) := by
    unfold mellin
    simp only [sub_self, Complex.cpow_zero, one_smul]
    exact integral_ofReal
  rw [hmel, OMACM2.cm2H_integral_Ioi_eq_two_mul hintR (fun x hx => cm8HE_theta_fe hFE hx),
    cm8HE_integral_theta_eq_tsum hκ hbound]
  congr 1
  ring

/-- **Hecke's argument, even case, with a numerical criterion.** If the theta-type series
`g t = ∑ c n * exp (-κ n t)` satisfies `g (1 / t) = t ^ 2 * g t` and
`∑ c n * exp (-κ n) / n > 0`, then the Dirichlet series `∑ c n / n ^ s` extends to an entire
function `L` with `L 1 ≠ 0`. Here `L s = Λ s * κ ^ s / Γ s`, where `Λ` is the Mellin transform
of `g`, and `Λ 1 = 2 / κ * ∑ c n * exp (-κ n) / n`. -/
theorem exists_entire_of_theta_fe_even (c : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t))
    (hnum : 0 < ∑' n : ℕ, c n * Real.exp (-κ * n) / n)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n : ℕ ↦ (c n : ℂ)) s) ∧ L 1 ≠ 0 := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hc0 : c 0 = 0 := cm8HE_c_zero hbound
  refine ⟨fun s =>
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s *
      (κ : ℂ) ^ s * (Complex.Gamma s)⁻¹, ?_, ?_, ?_⟩
  · -- `L` is entire
    exact ((cm8HE_mellin_theta_entire hκ hbound hFE).1.mul
      (differentiable_id.const_cpow (Or.inl hκc))).mul Complex.differentiable_one_div_Gamma
  · -- `L` is the Dirichlet series on the half-plane of absolute convergence
    intro s hs
    have hs0 : 0 < s.re := by linarith
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hpow : (κ : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hκc h.1
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s *
      (κ : ℂ) ^ s * (Complex.Gamma s)⁻¹ = _
    rw [cm8HE_mellin_theta_eq hκ hc0 hbound hs0 (hsum s hs), Complex.cpow_neg]
    field_simp
  · -- the value at `1`
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 *
      (κ : ℂ) ^ (1 : ℂ) * (Complex.Gamma 1)⁻¹ ≠ 0
    rw [Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one,
      cm8HE_mellin_theta_one hκ hbound hFE]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_pos (div_pos two_pos hκ) hnum).ne') hκc

end OMACM8

end cm8HE_piece

section cm8NumB_piece

namespace OMACM8




/-! #### The numerical criterion for the twisted series of conductor 32 (package NumB)

Write `κ = π / √8`, `x = exp (-κ)` and `T n = cmTw n * exp (-κ n) / n`.
The claim is `0 < ∑ T n`. The proof:

* `cmTw n = 0` unless `n ≡ 1 (mod 4)` (`OMACM.cmD_coeff_eq_zero`) and `cmTw 1 = 1`, so the terms
  with `n < 5` add up to `T 1 = x` (`cm8NumB_head`; the term `n = 0` is `0` in any case);
* `|T n| ≤ 3 * x ^ n` for all `n`, by the given bound `|cmTw n| ≤ 3 * n` (`cm8NumB_abs_term_le`),
  so the series converges absolutely (`cm8NumB_summable`) and the terms with `5 ≤ n` add up to at
  least `-(3 * x ^ 5 / (1 - x))` (`cm8NumB_tail_ge`);
* `1 ≤ κ` because `√8 ≤ 3 < π`, hence `2 ≤ 1 + κ ≤ exp κ` and `0 < x ≤ 1 / 2`
  (`cm8NumB_x_le`);
* for `0 < x ≤ 1 / 2`: `3 * x ^ 4 ≤ 3 / 16 < 1 / 2 ≤ 1 - x`, hence `3 * x ^ 5 / (1 - x) < x`.

The names of all auxiliary declarations start with `cm8NumB_`. -/

/-- `1 ≤ κ = π / √8`, because `√8 ≤ 3 < π`. -/
lemma cm8NumB_kappa_ge_one : (1 : ℝ) ≤ Real.pi / Real.sqrt 8 := by
  have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h80 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_gt_three
  rw [le_div_iff₀ h80]
  linarith

lemma cm8NumB_x_pos : 0 < Real.exp (-(Real.pi / Real.sqrt 8)) := Real.exp_pos _

/-- `x = exp (-π / √8) ≤ 1 / 2`. -/
lemma cm8NumB_x_le : Real.exp (-(Real.pi / Real.sqrt 8)) ≤ 1 / 2 := by
  have hk := cm8NumB_kappa_ge_one
  have h1 := Real.add_one_le_exp (Real.pi / Real.sqrt 8)
  have h2 : (2 : ℝ) ≤ Real.exp (Real.pi / Real.sqrt 8) := by linarith
  have h3 : Real.exp (Real.pi / Real.sqrt 8) * Real.exp (-(Real.pi / Real.sqrt 8)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Real.exp_pos (-(Real.pi / Real.sqrt 8))).le]

lemma cm8NumB_x_lt_one : Real.exp (-(Real.pi / Real.sqrt 8)) < 1 := by
  have h := cm8NumB_x_le
  linarith

/-- `exp (-κ n) = x ^ n`. -/
lemma cm8NumB_exp_eq (n : ℕ) :
    Real.exp (-(Real.pi / Real.sqrt 8) * n) = Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The general term of the series. -/
noncomputable def cm8NumB_term (n : ℕ) : ℝ :=
  (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n) / n

/-- The twisted coefficient vanishes unless `n ≡ 1 (mod 4)`. -/
lemma cm8NumB_cmTw_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cmTw n = 0 := by
  rw [cmTw, OMACM.cmD_coeff_eq_zero h, mul_zero]

/-- The twisted coefficient at `1`. -/
lemma cm8NumB_cmTw_one : cmTw 1 = 1 := by
  rw [cmTw, OMACM.cmCoeff_one, mul_one]
  rfl

/-- The given bound `|cmTw n| ≤ 3 * n`, as an inequality between real numbers. -/
lemma cm8NumB_abs_coeff_le (n : ℕ) : |(cmTw n : ℝ)| ≤ 3 * n := by
  have h : ((|cmTw n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr (abs_cmTw_le n)
  rw [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h
  exact h

/-- The general term is at most `3 * x ^ n` in absolute value. -/
lemma cm8NumB_abs_term_le (n : ℕ) :
    |cm8NumB_term n| ≤ 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
  have hx0 := cm8NumB_x_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cm8NumB_term, Nat.cast_zero, div_zero, abs_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [cm8NumB_term, cm8NumB_exp_eq, abs_div, abs_mul, abs_of_pos hn0,
      abs_of_pos (pow_pos hx0 n), div_le_iff₀ hn0]
    calc |(cmTw n : ℝ)| * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n
        ≤ 3 * n * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n :=
          mul_le_mul_of_nonneg_right (cm8NumB_abs_coeff_le n) (pow_pos hx0 n).le
      _ = 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n * n := by ring

/-- The series converges absolutely. -/
lemma cm8NumB_summable : Summable cm8NumB_term := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one cm8NumB_x_pos.le cm8NumB_x_lt_one).mul_left 3) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact cm8NumB_abs_term_le n

/-- The terms with `n < 5`. -/
lemma cm8NumB_head :
    ∑ i ∈ Finset.range 5, cm8NumB_term i = Real.exp (-(Real.pi / Real.sqrt 8)) := by
  have t0 : cm8NumB_term 0 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t1 : cm8NumB_term 1 = Real.exp (-(Real.pi / Real.sqrt 8)) := by
    rw [cm8NumB_term, cm8NumB_cmTw_one, Int.cast_one, one_mul, Nat.cast_one, mul_one, div_one]
  have t2 : cm8NumB_term 2 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t3 : cm8NumB_term 3 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t4 : cm8NumB_term 4 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [t0, t1, t2, t3, t4]
  ring

/-- The terms with `5 ≤ n`. -/
lemma cm8NumB_tail_ge :
    -(3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 *
        (1 - Real.exp (-(Real.pi / Real.sqrt 8)))⁻¹) ≤
      ∑' n : ℕ, cm8NumB_term (n + 5) := by
  have hx0 := cm8NumB_x_pos
  have hx1 := cm8NumB_x_lt_one
  have hg := ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left
    (3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5)).neg
  refine hasSum_le (fun n ↦ ?_) hg ((summable_nat_add_iff 5).mpr cm8NumB_summable).hasSum
  have h := cm8NumB_abs_term_le (n + 5)
  have h2 : 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ (n + 5) =
      3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
    rw [pow_add]
    ring
  have h3 := neg_abs_le (cm8NumB_term (n + 5))
  linarith

/-- **NumB.** The numerical criterion for the twisted series of conductor 32. -/
theorem tsum_cmTw_pos :
    0 < ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n) / n := by
  show 0 < ∑' n : ℕ, cm8NumB_term n
  rw [← cm8NumB_summable.sum_add_tsum_nat_add 5, cm8NumB_head]
  have htail := cm8NumB_tail_ge
  have hx0 := cm8NumB_x_pos
  have hx := cm8NumB_x_le
  have h4 : Real.exp (-(Real.pi / Real.sqrt 8)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hx0.le hx 4
  have h1 : 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 *
      (1 - Real.exp (-(Real.pi / Real.sqrt 8)))⁻¹ < Real.exp (-(Real.pi / Real.sqrt 8)) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h4), mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  linarith

end OMACM8

end cm8NumB_piece

section cm8NumD_piece

namespace OMACM8



/-! ### NumD: the numerical criterion for the twisted series of conductor 256

Write `κ = π / 8` and `x = exp (-κ)`, so that the general term of the series is
`cm2Tw n * x ^ n / n` (`cm8NumD_term_eq`). The claim is `0 < ∑ cm2Tw n * x ^ n / n`. The proof:

* `|chi8Z n| ≤ 1` and `|cm2Coeff n| ≤ 2 * n` (`OMACM2.cm2G_abs_coeff_le_two`), so
  `|cm2Tw n * x ^ n / n| ≤ 2 * x ^ n` for all `n` (`cm8NumD_abs_term_le`; the term with `n = 0`
  is `0`), and the series converges absolutely (`cm8NumD_summable`);
* `cm2Tw n` for `n ≤ 17` is `1, 4, -3, 4, -2` at `n = 1, 5, 9, 13, 17` and `0` otherwise
  (`cm8NumD_tw_values`, from `OMACM2.cm2Ib_coeff_values`), so the terms with `n < 18` add up to
  `x + 4 x ^ 5 / 5 - 3 x ^ 9 / 9 + 4 x ^ 13 / 13 - 2 x ^ 17 / 17` (`cm8NumD_head`);
* the terms with `18 ≤ n` add up to at least `-2 x ^ 18 / (1 - x)`, which is at least `-0.0063`
  (`cm8NumD_tail_ge`);
* `0.606 ≤ x ≤ 0.681` (`OMACM2.cm2Ib_x_ge`, `OMACM2.cm2Ib_x_le`), so the sum is at least
  `0.606 - 0.0316 / 3 - 2 * 0.00146 / 17 - 0.0063 > 0.58`.

The names of all auxiliary declarations start with `cm8NumD_`. -/

/-- The general term of the series. -/
noncomputable def cm8NumD_term (n : ℕ) : ℝ :=
  (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n) / n

lemma cm8NumD_exp_eq (n : ℕ) :
    Real.exp (-(Real.pi / 8) * n) = Real.exp (-(Real.pi / 8)) ^ n := by
  rw [mul_comm, Real.exp_nat_mul]

lemma cm8NumD_x_pos : 0 < Real.exp (-(Real.pi / 8)) := Real.exp_pos _

lemma cm8NumD_x_lt_one : Real.exp (-(Real.pi / 8)) < 1 := by
  have h := OMACM2.cm2Ib_x_le
  linarith

/-- The general term is `cm2Tw n * x ^ n / n` with `x = exp (-π / 8)`. -/
lemma cm8NumD_term_eq (n : ℕ) :
    cm8NumD_term n = (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8)) ^ n / n := by
  rw [cm8NumD_term, cm8NumD_exp_eq]

/-- The character `chi8Z` takes the values `1`, `-1` and `0`. -/
lemma cm8NumD_abs_chi8Z_le (n : ℕ) : |chi8Z n| ≤ 1 := by
  unfold chi8Z
  split_ifs
  · exact abs_one.le
  · rw [abs_neg]
    exact abs_one.le
  · rw [abs_zero]
    exact zero_le_one

/-- `|cm2Tw n| ≤ 2 * n`, as an inequality between real numbers. -/
lemma cm8NumD_abs_tw_le (n : ℕ) : |(cm2Tw n : ℝ)| ≤ 2 * n := by
  have h1 : |cm2Tw n| ≤ 2 * (n : ℤ) := by
    rw [cm2Tw, abs_mul]
    calc |chi8Z n| * |OMACM2.cm2Coeff n| ≤ 1 * |OMACM2.cm2Coeff n| :=
          mul_le_mul_of_nonneg_right (cm8NumD_abs_chi8Z_le n) (abs_nonneg _)
      _ = |OMACM2.cm2Coeff n| := one_mul _
      _ ≤ 2 * (n : ℤ) := OMACM2.cm2G_abs_coeff_le_two n
  have h' : ((|cm2Tw n| : ℤ) : ℝ) ≤ ((2 * (n : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h1
  rw [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h'
  exact h'

/-- The general term is at most `2 * x ^ n` in absolute value. -/
lemma cm8NumD_abs_term_le (n : ℕ) :
    |cm8NumD_term n| ≤ 2 * Real.exp (-(Real.pi / 8)) ^ n := by
  have hx0 := cm8NumD_x_pos
  rw [cm8NumD_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, div_zero, abs_zero, pow_zero, mul_one]
    exact zero_le_two
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_mul, abs_of_pos hn0, abs_of_pos (pow_pos hx0 n), div_le_iff₀ hn0]
    calc |(cm2Tw n : ℝ)| * Real.exp (-(Real.pi / 8)) ^ n
        ≤ 2 * n * Real.exp (-(Real.pi / 8)) ^ n :=
          mul_le_mul_of_nonneg_right (cm8NumD_abs_tw_le n) (pow_pos hx0 n).le
      _ = 2 * Real.exp (-(Real.pi / 8)) ^ n * n := by ring

/-- The series converges absolutely: it is dominated by a geometric series. -/
lemma cm8NumD_summable : Summable cm8NumD_term := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one cm8NumD_x_pos.le cm8NumD_x_lt_one).mul_left 2)
    fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact cm8NumD_abs_term_le n

/-- The coefficients `cm2Tw n` for `n ≤ 17`, one by one. -/
lemma cm8NumD_tw_values :
    cm2Tw 0 = 0 ∧ cm2Tw 1 = 1 ∧ cm2Tw 2 = 0 ∧ cm2Tw 3 = 0 ∧ cm2Tw 4 = 0 ∧
      cm2Tw 5 = 4 ∧ cm2Tw 6 = 0 ∧ cm2Tw 7 = 0 ∧ cm2Tw 8 = 0 ∧ cm2Tw 9 = -3 ∧
      cm2Tw 10 = 0 ∧ cm2Tw 11 = 0 ∧ cm2Tw 12 = 0 ∧ cm2Tw 13 = 4 ∧
      cm2Tw 14 = 0 ∧ cm2Tw 15 = 0 ∧ cm2Tw 16 = 0 ∧ cm2Tw 17 = -2 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ :=
    OMACM2.cm2Ib_coeff_values
  simp only [cm2Tw, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
    c17]
  decide

/-- The terms with `n < 18`. -/
lemma cm8NumD_head :
    ∑ i ∈ Finset.range 18, cm8NumD_term i =
      Real.exp (-(Real.pi / 8)) + 4 * Real.exp (-(Real.pi / 8)) ^ 5 / 5 -
        3 * Real.exp (-(Real.pi / 8)) ^ 9 / 9 + 4 * Real.exp (-(Real.pi / 8)) ^ 13 / 13 -
        2 * Real.exp (-(Real.pi / 8)) ^ 17 / 17 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ :=
    cm8NumD_tw_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cm8NumD_term_eq]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17]
  push_cast
  ring

/-- The terms with `18 ≤ n`: at least `-2 x ^ 18 / (1 - x)`. -/
lemma cm8NumD_tail_ge : -(0.0063 : ℝ) ≤ ∑' n : ℕ, cm8NumD_term (n + 18) := by
  have hx0 := cm8NumD_x_pos
  have hx1 := cm8NumD_x_lt_one
  have hx := OMACM2.cm2Ib_x_le
  have hg := ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left
    (2 * Real.exp (-(Real.pi / 8)) ^ 18)).neg
  have hle : -(2 * Real.exp (-(Real.pi / 8)) ^ 18 * (1 - Real.exp (-(Real.pi / 8)))⁻¹) ≤
      ∑' n : ℕ, cm8NumD_term (n + 18) := by
    refine hasSum_le (fun n ↦ ?_) hg ((summable_nat_add_iff 18).mpr cm8NumD_summable).hasSum
    have h := cm8NumD_abs_term_le (n + 18)
    have h3 := neg_abs_le (cm8NumD_term (n + 18))
    have e : 2 * Real.exp (-(Real.pi / 8)) ^ (n + 18) =
        2 * Real.exp (-(Real.pi / 8)) ^ 18 * Real.exp (-(Real.pi / 8)) ^ n := by
      rw [pow_add]
      ring
    linarith
  have hB : Real.exp (-(Real.pi / 8)) ^ 18 ≤ (0.000993 : ℝ) :=
    calc Real.exp (-(Real.pi / 8)) ^ 18 ≤ (0.681 : ℝ) ^ 18 := by gcongr
      _ ≤ 0.000993 := by norm_num
  have hD : (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤ (3.14 : ℝ) :=
    calc (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤ (0.319 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
      _ ≤ 3.14 := by norm_num
  have hD0 : 0 ≤ (1 - Real.exp (-(Real.pi / 8)))⁻¹ := inv_nonneg.mpr (by linarith)
  have hprod : 2 * Real.exp (-(Real.pi / 8)) ^ 18 * (1 - Real.exp (-(Real.pi / 8)))⁻¹ ≤
      2 * 0.000993 * 3.14 := by
    gcongr
  have hnum : (2 : ℝ) * 0.000993 * 3.14 ≤ 0.0063 := by norm_num
  linarith

/-- **NumD.** The numerical criterion at `s = 1` for the twisted series of conductor 256. -/
theorem tsum_cm2Tw_pos :
    0 < ∑' n : ℕ, (cm2Tw n : ℝ) * Real.exp (-(Real.pi / 8) * n) / n := by
  show 0 < ∑' n : ℕ, cm8NumD_term n
  rw [← cm8NumD_summable.sum_add_tsum_nat_add 18, cm8NumD_head]
  have htail := cm8NumD_tail_ge
  have hx := OMACM2.cm2Ib_x_le
  have hx' := OMACM2.cm2Ib_x_ge
  have h5 : 0 ≤ Real.exp (-(Real.pi / 8)) ^ 5 := by positivity
  have h13 : 0 ≤ Real.exp (-(Real.pi / 8)) ^ 13 := by positivity
  have h9 : Real.exp (-(Real.pi / 8)) ^ 9 ≤ (0.0316 : ℝ) :=
    calc Real.exp (-(Real.pi / 8)) ^ 9 ≤ (0.681 : ℝ) ^ 9 := by gcongr
      _ ≤ 0.0316 := by norm_num
  have h17 : Real.exp (-(Real.pi / 8)) ^ 17 ≤ (0.00146 : ℝ) :=
    calc Real.exp (-(Real.pi / 8)) ^ 17 ≤ (0.681 : ℝ) ^ 17 := by gcongr
      _ ≤ 0.00146 := by norm_num
  linarith

end OMACM8

end cm8NumD_piece

namespace OMACM8

/-! ## Glue (coordinator) -/

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : ℤ} (k : ℕ)
    (h : d = 2 ^ k ∨ d = -2 ^ k) : ¬ (p : ℤ) ∣ d := by
  intro hd
  have h' : (p : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    rcases h with h | h
    · rw [h] at hd; simpa using hd
    · rw [h] at hd; simpa using (dvd_neg.mp hd)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')))

/-- The trace of Frobenius of `y² = x³ - 4x` at an odd prime. -/
theorem trace_W4 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      OMACM.cmCoeff p := by
  haveI := OMACM.isElliptic_E4
  have hb := (OMAAE.bridge OMACM.E4 OMACM.W4 1 (by rw [one_smul, OMACM.W4_map_eq]) p hp.out
    (OMACM.not_dvd_W4_Δ hp.out hp2)).1
  rw [← hb, OMACM.LFunction_E4_prime hp.out hp2]

/-- The trace of Frobenius of `y² = x³ - 2x` at an odd prime. -/
theorem trace_W2 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (OMACM2.W2.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      OMACM2.cm2Coeff p := by
  haveI := OMACM2.isElliptic_E2
  have hb := (OMAAE.bridge OMACM2.E2 OMACM2.W2 1 (by rw [one_smul, OMACM2.W2_map_eq]) p hp.out
    (OMACM2.not_dvd_W2_Δ hp.out hp2)).1
  rw [← hb, OMACM2.LFunction_E2_prime hp.out hp2]

/-- Generic identification of the coefficients of the L-function with a multiplicative sequence. -/
theorem LFunction_eq_of (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E)
    (hΔ : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ W.Δ)
    (c : ℕ → ℤ) (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cmul : ∀ {m n : ℕ}, m.Coprime n → c (m * n) = c m * c n)
    (c2 : ∀ j : ℕ, c (2 ^ (j + 1)) = 0)
    (crec : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ j : ℕ,
      c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - (p : ℤ) * c (p ^ j))
    (h2 : ∀ j : ℕ, E.LFunction (2 ^ (j + 1)) = 0)
    (hp : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = c p)
    (n : ℕ) : E.LFunction n = c n := by
  have hmult := OMAHecke.isMultiplicative_LFunction (E : WeierstrassCurve ℚ)
  have hg : ArithmeticFunction.IsMultiplicative (⟨c, c0⟩ : ArithmeticFunction ℤ) :=
    ⟨c1, fun {m n} h ↦ cmul h⟩
  have key : (E.LFunction : ArithmeticFunction ℤ) = ⟨c, c0⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show E.LFunction (p ^ i) = c (p ^ i)
    by_cases hp2 : p = 2
    · subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, c1]
      · rw [h2, c2]
    · haveI : Fact p.Prime := ⟨hpp⟩
      have hb := OMAAE.bridge E W 1 (by rw [one_smul, hW]) p hpp (hΔ p hpp hp2)
      have h1 : E.LFunction p = c p := by rw [hb.1, hp p hp2]
      induction i using Nat.twoStepInduction with
      | zero => rw [pow_zero, hmult.map_one, c1]
      | one => rw [pow_one, h1]
      | more j ih0 ih1 => rw [hb.2 j, crec hpp hp2 j, ih0, ih1, h1]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f n) key

/-- Weak BSD passes to a curve with the same L-function and the same rank. -/
theorem weakBSD_of_LFunction_eq (E E' : WeierstrassCurve.Affine ℚ)
    (hL : ∀ n : ℕ, E'.LFunction n = E.LFunction n)
    (hr : Module.finrank ℤ E'.Point = Module.finrank ℤ E.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  obtain ⟨L, ⟨hmer, hLeq⟩, hord⟩ := h
  refine ⟨L, ⟨hmer, fun s hs ↦ ?_⟩, by rw [hr]; exact hord⟩
  rw [hLeq s hs]
  show LSeries ((↑) ∘ E.LFunction) s = LSeries ((↑) ∘ E'.LFunction) s
  congr 1
  funext n
  simp [hL n]

/-- Rank 0 and an entire continuation that does not vanish at 1 give weak BSD. -/
theorem weakBSD_of_entire_ne_zero (E : WeierstrassCurve.Affine ℚ) (c : ℕ → ℤ)
    (hE : ∀ n : ℕ, E.LFunction n = c n) (hrank : Module.finrank ℤ E.Point = 0)
    (hL : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n : ℕ ↦ (((c n : ℤ) : ℝ) : ℂ)) s) ∧ L 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hLdiff, hLeq, hL1⟩ := hL
  refine ⟨L, ⟨fun z ↦ (hLdiff.analyticAt z).meromorphicAt, fun s hs ↦ ?_⟩, ?_⟩
  · rw [hLeq s hs]
    show LSeries (fun n : ℕ ↦ (((c n : ℤ) : ℝ) : ℂ)) s = LSeries ((↑) ∘ E.LFunction) s
    congr 1
    funext n
    simp [hE n]
  · rw [hrank, (hLdiff.analyticAt 1).meromorphicOrderAt_eq,
      (hLdiff.analyticAt 1).analyticOrderAt_eq_zero.mpr hL1]
    rfl

theorem real_bound {c : ℕ → ℤ} (h : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    |((c n : ℤ) : ℝ)| ≤ 3 * n := by
  have h' : ((|c n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h n
  simpa using h'

theorem real_summable {c : ℕ → ℤ}
    (h : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ ((c n : ℤ) : ℂ)) s) (s : ℂ)
    (hs : 3 / 2 < s.re) : LSeriesSummable (fun n : ℕ ↦ (((c n : ℤ) : ℝ) : ℂ)) s := by
  have e : (fun n : ℕ ↦ (((c n : ℤ) : ℝ) : ℂ)) = fun n : ℕ ↦ ((c n : ℤ) : ℂ) := by
    funext n
    simp
  rw [e]
  exact h s hs

/-! ### D = -1 (same L-function as D = 4) -/

theorem Wn1_map_eq : Wn1.map (Int.castRingHom ℚ) = En1 := by ext <;> simp [Wn1]
theorem Wn1_Δ : Wn1.Δ = -2 ^ 6 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem LFunction_En1_eq (n : ℕ) : En1.LFunction n = OMACM.cmCoeff n := by
  haveI := isElliptic_En1
  exact LFunction_eq_of En1 Wn1 Wn1_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 6 (Or.inr Wn1_Δ))
    OMACM.cmCoeff OMACM.cmCoeff_zero OMACM.cmCoeff_one (fun h ↦ OMACM.cmCoeff_mul h)
    OMACM.cmCoeff_two_pow (fun hp hp2 j ↦ OMACM.cmCoeff_prime_pow hp hp2 j)
    LFunction_En1_two_pow (fun p _ hp2 ↦ by rw [card_point_Wn1 p hp2, trace_W4 p hp2]) n

/-- **Weak BSD for `y² = x³ + x`.** -/
theorem weakBSD_En1 : WeierstrassCurve.Affine.NumberField.WeakBSD En1 :=
  weakBSD_of_LFunction_eq OMACM.E4 En1
    (fun n ↦ by rw [LFunction_En1_eq, OMACM.LFunction_E4_eq])
    (by rw [finrank_point_En1, OMACM.finrank_point_E4]) OMACM.weakBSD_E4

/-! ### D = 1 and D = -4 (the twist of the L-function of D = 4) -/

theorem W1_map_eq : W1.map (Int.castRingHom ℚ) = E1 := by ext <;> simp [W1]
theorem W1_Δ : W1.Δ = 2 ^ 6 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
theorem Wn4_map_eq : Wn4.map (Int.castRingHom ℚ) = En4 := by ext <;> simp [Wn4]
theorem Wn4_Δ : Wn4.Δ = -2 ^ 12 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem LFunction_E1_eq (n : ℕ) : E1.LFunction n = cmTw n := by
  haveI := isElliptic_E1
  exact LFunction_eq_of E1 W1 W1_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 6 (Or.inl W1_Δ))
    cmTw cmTw_zero cmTw_one (fun h ↦ cmTw_mul h) cmTw_two_pow
    (fun hp hp2 j ↦ cmTw_prime_pow hp hp2 j) LFunction_E1_two_pow
    (fun p _ hp2 ↦ by rw [card_point_W1 p hp2, trace_W4 p hp2]; rfl) n

theorem LFunction_En4_eq (n : ℕ) : En4.LFunction n = cmTw n := by
  haveI := isElliptic_En4
  exact LFunction_eq_of En4 Wn4 Wn4_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 12 (Or.inr Wn4_Δ))
    cmTw cmTw_zero cmTw_one (fun h ↦ cmTw_mul h) cmTw_two_pow
    (fun hp hp2 j ↦ cmTw_prime_pow hp hp2 j) LFunction_En4_two_pow
    (fun p _ hp2 ↦ by rw [card_point_Wn4 p hp2, trace_W4 p hp2]; rfl) n

/-- **Weak BSD for `y² = x³ - x`.** -/
theorem weakBSD_E1 : WeierstrassCurve.Affine.NumberField.WeakBSD E1 :=
  weakBSD_of_entire_ne_zero E1 cmTw LFunction_E1_eq finrank_point_E1
    (exists_entire_of_theta_fe_even (fun n : ℕ ↦ ((cmTw n : ℤ) : ℝ)) (Real.pi / Real.sqrt 8)
      (by positivity) (real_bound abs_cmTw_le) (fun t ht ↦ thetaTw_functional_equation ht)
      tsum_cmTw_pos (real_summable fun s hs ↦ lseriesSummable_cmTw hs))

/-- **Weak BSD for `y² = x³ + 4x`.** -/
theorem weakBSD_En4 : WeierstrassCurve.Affine.NumberField.WeakBSD En4 :=
  weakBSD_of_LFunction_eq E1 En4 (fun n ↦ by rw [LFunction_En4_eq, LFunction_E1_eq])
    (by rw [finrank_point_En4, finrank_point_E1]) weakBSD_E1

/-! ### D = -8 (same L-function as D = 2, rank 1) -/

theorem Wn8_map_eq : Wn8.map (Int.castRingHom ℚ) = En8 := by ext <;> simp [Wn8]
theorem Wn8_Δ : Wn8.Δ = -2 ^ 15 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem LFunction_En8_eq (n : ℕ) : En8.LFunction n = OMACM2.cm2Coeff n := by
  haveI := isElliptic_En8
  exact LFunction_eq_of En8 Wn8 Wn8_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 15 (Or.inr Wn8_Δ))
    OMACM2.cm2Coeff OMACM2.cm2Coeff_zero OMACM2.cm2Coeff_one (fun h ↦ OMACM2.cm2Coeff_mul h)
    OMACM2.cm2Coeff_two_pow (fun hp hp2 j ↦ OMACM2.cm2Coeff_prime_pow hp hp2 j)
    LFunction_En8_two_pow (fun p _ hp2 ↦ by rw [card_point_Wn8 p hp2, trace_W2 p hp2]) n

/-- **Weak BSD for `y² = x³ + 8x`**, whose rank is 1. -/
theorem weakBSD_En8 : WeierstrassCurve.Affine.NumberField.WeakBSD En8 :=
  weakBSD_of_LFunction_eq OMACM2.E2 En8
    (fun n ↦ by rw [LFunction_En8_eq, OMACM2.LFunction_E2_eq])
    (by rw [finrank_point_En8, OMACM2.finrank_point_E2]) OMACM2.weakBSD_E2

/-! ### D = -2 and D = 8 (the twist of the L-function of D = 2) -/

theorem Wn2_map_eq : Wn2.map (Int.castRingHom ℚ) = En2 := by ext <;> simp [Wn2]
theorem Wn2_Δ : Wn2.Δ = -2 ^ 9 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
theorem W8_map_eq : W8.map (Int.castRingHom ℚ) = E8 := by ext <;> simp [W8]
theorem W8_Δ : W8.Δ = 2 ^ 15 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem LFunction_En2_eq (n : ℕ) : En2.LFunction n = cm2Tw n := by
  haveI := isElliptic_En2
  exact LFunction_eq_of En2 Wn2 Wn2_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 9 (Or.inr Wn2_Δ))
    cm2Tw cm2Tw_zero cm2Tw_one (fun h ↦ cm2Tw_mul h) cm2Tw_two_pow
    (fun hp hp2 j ↦ cm2Tw_prime_pow hp hp2 j) LFunction_En2_two_pow
    (fun p _ hp2 ↦ by rw [card_point_Wn2 p hp2, trace_W2 p hp2]; rfl) n

theorem LFunction_E8_eq (n : ℕ) : E8.LFunction n = cm2Tw n := by
  haveI := isElliptic_E8
  exact LFunction_eq_of E8 W8 W8_map_eq
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 15 (Or.inl W8_Δ))
    cm2Tw cm2Tw_zero cm2Tw_one (fun h ↦ cm2Tw_mul h) cm2Tw_two_pow
    (fun hp hp2 j ↦ cm2Tw_prime_pow hp hp2 j) LFunction_E8_two_pow
    (fun p _ hp2 ↦ by rw [card_point_W8 p hp2, trace_W2 p hp2]; rfl) n

/-- **Weak BSD for `y² = x³ + 2x`.** -/
theorem weakBSD_En2 : WeierstrassCurve.Affine.NumberField.WeakBSD En2 :=
  weakBSD_of_entire_ne_zero En2 cm2Tw LFunction_En2_eq finrank_point_En2
    (exists_entire_of_theta_fe_even (fun n : ℕ ↦ ((cm2Tw n : ℤ) : ℝ)) (Real.pi / 8)
      (by positivity) (real_bound abs_cm2Tw_le) (fun t ht ↦ theta2Tw_functional_equation ht)
      tsum_cm2Tw_pos (real_summable fun s hs ↦ lseriesSummable_cm2Tw hs))

/-- **Weak BSD for `y² = x³ - 8x`.** -/
theorem weakBSD_E8 : WeierstrassCurve.Affine.NumberField.WeakBSD E8 :=
  weakBSD_of_LFunction_eq En2 E8 (fun n ↦ by rw [LFunction_E8_eq, LFunction_En2_eq])
    (by rw [finrank_point_E8, finrank_point_En2]) weakBSD_En2

end OMACM8

/-! ## Summary: the eight curves -/

namespace OMAJ1728

/-- **The weak Birch and Swinnerton-Dyer conjecture for the eight elliptic curves `y² = x³ - D x`
with `D = ±1, ±2, ±4, ±8`**: the elliptic curves over `ℚ` with j-invariant 1728 and good reduction
outside 2. -/
theorem weakBSD (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (⟨0, 0, 0, ((-D : ℤ) : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using OMACM8.weakBSD_E1
  · simpa using OMACM8.weakBSD_En1
  · simpa using OMACM2.weakBSD_E2
  · simpa using OMACM8.weakBSD_En2
  · simpa using OMACM.weakBSD_E4
  · simpa using OMACM8.weakBSD_En4
  · simpa using OMACM8.weakBSD_E8
  · simpa using OMACM8.weakBSD_En8

theorem curve_eq (a : ℤ) (b : ℚ) (h : (a : ℚ) = b) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) = ⟨0, 0, 0, b, 0⟩ := by rw [h]

/-- The ranks of the eight curves: 1 for `D = 2` and `D = -8`, and 0 for the six others. -/
theorem finrank_point (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) :
    Module.finrank ℤ (WeierstrassCurve.Affine.Point
        (⟨0, 0, 0, ((-D : ℤ) : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) =
      if D = 2 ∨ D = -8 then 1 else 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [curve_eq (-1) (-1) (by norm_num), if_neg (by decide)]
    exact OMACM8.finrank_point_E1
  · rw [curve_eq (- -1) 1 (by norm_num), if_neg (by decide)]
    exact OMACM8.finrank_point_En1
  · rw [curve_eq (-2) (-2) (by norm_num), if_pos (by decide)]
    exact OMACM2.finrank_point_E2
  · rw [curve_eq (- -2) 2 (by norm_num), if_neg (by decide)]
    exact OMACM8.finrank_point_En2
  · rw [curve_eq (-4) (-4) (by norm_num), if_neg (by decide)]
    exact OMACM.finrank_point_E4
  · rw [curve_eq (- -4) 4 (by norm_num), if_neg (by decide)]
    exact OMACM8.finrank_point_En4
  · rw [curve_eq (-8) (-8) (by norm_num), if_neg (by decide)]
    exact OMACM8.finrank_point_E8
  · rw [curve_eq (- -8) 8 (by norm_num), if_pos (by decide)]
    exact OMACM8.finrank_point_En8

end OMAJ1728

/-- Each theorem is the instance of the catalogue statement `WeierstrassCurve.Affine.Rat.weakBSD`
at its curve. -/
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.E1 OMACM8.isElliptic_E1) :=
  OMACM8.weakBSD_E1
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.En1 OMACM8.isElliptic_En1) :=
  OMACM8.weakBSD_En1
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM2.E2 OMACM2.isElliptic_E2) :=
  OMACM2.weakBSD_E2
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.En2 OMACM8.isElliptic_En2) :=
  OMACM8.weakBSD_En2
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM.E4 OMACM.isElliptic_E4) :=
  OMACM.weakBSD_E4
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.En4 OMACM8.isElliptic_En4) :=
  OMACM8.weakBSD_En4
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.E8 OMACM8.isElliptic_E8) :=
  OMACM8.weakBSD_E8
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM8.En8 OMACM8.isElliptic_En8) :=
  OMACM8.weakBSD_En8

namespace OMATW

/-- The curve `y² = x³ - D n² x`. -/
abbrev ETw (D n : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, ((-(D * n ^ 2) : ℤ) : ℚ), 0⟩

/-- The coefficients of the L-function of `y² = x³ - D x` for the eight values of `D`. -/
noncomputable def baseCoeff (D : ℤ) : ℕ → ℤ :=
  if D = 4 ∨ D = -1 then OMACM.cmCoeff
  else if D = 1 ∨ D = -4 then OMACM8.cmTw
  else if D = 2 ∨ D = -8 then OMACM2.cm2Coeff
  else OMACM8.cm2Tw

/-- The coefficients of the L-function of the twisted curve `y² = x³ - D n² x`. -/
noncomputable def twCoeff (D n : ℤ) (m : ℕ) : ℤ := jacobiSym n m * baseCoeff D m

/-- The sequence attached to two weight functions: the sum over the integer points of the circle
`a² + b² = m` of `φa a b * a + φb a b * b`. -/
noncomputable def latticeCoeff (φa φb : ℤ → ℤ → ℤ) (m : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m), (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)

/-- Weights that are periodic of period `M` in each variable. -/
def IsPeriodic2 (M : ℕ) (φ : ℤ → ℤ → ℤ) : Prop :=
  ∀ a b : ℤ, φ (a + M) b = φ a b ∧ φ a (b + M) = φ a b

end OMATW

section tw4A1_piece

namespace OMATW

/- Package A1 of the project on the quadratic twists y^2 = x^3 - D n^2 x: additive reduction at
  an odd prime for the curves y^2 = x^3 + a x over the rationals. If the odd prime p divides the
  integer a and p ^ 4 does not, then the coefficients of the L-function of Mathlib at the powers
  of p vanish.

  The package theorem is LFunction_prime_pow_of_additive, at the end of the file; the helper
  lemmas are named tw4A1_*. The file is the analogue for an odd prime of the file
  cm8P2a_final.lean of the project on the curves y^2 = x^3 - D x (namespace OMACM8, the prime 2),
  and uses the general lemmas of the file cm2F_final.lean (namespace OMACM2) from the library.
  Outline of the proof:
  (1) the coefficient of the L-function at p ^ k is the coefficient of index k of the local
      power series at the place of p (OMACM2.cm2F_LFunction_prime_pow);
  (2) the maximal ideal of the completed integers at the place of p is generated by p
      (OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm);
  (3) over a discrete valuation ring with a uniformizer π that does not divide 2, the equation
      y^2 = x^3 + a x is minimal when π ^ 4 does not divide a: its discriminant is -64 a ^ 3, and
      the discriminant of an integral Weierstrass equation changes by the twelfth power of the
      parameter u of the variable change, so that a variable change to an integral equation with
      a discriminant of smaller order would force π ^ 12 to divide 64 a ^ 3, hence a ^ 3 since π
      is prime and does not divide 2, that is π ^ 4 to divide a
      (tw4A1_pow_dvd_of_pow_dvd_cube, tw4A1_isMinimal_of_uniformizer); its invariant c4 is
      -48 a, and both the discriminant and c4 are divisible by π when π divides a;
  (4) in a discrete valuation ring with uniformizer the prime number p, an integer that is
      divisible by p ^ k in the ring is divisible by p ^ k in the integers
      (tw4A1_dvd_of_intCast, tw4A1_pow_dvd_of_intCast); in particular p does not divide 2 in the
      ring when p is odd;
  (5) two minimal equations are related by a variable change whose parameter u has valuation 1,
      so the minimal equation chosen by Mathlib has a discriminant and an invariant c4 of positive
      order as well: the reduction is neither good nor multiplicative and the local polynomial
      is 1 (OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal, tw4A1_localPolynomial);
  (6) the inverse of the power series 1 is 1, whose coefficients of positive index vanish.
  This package uses no definition of the interface file and no result of the other packages of
  the project. -/

section tw4A1_Divisibility

/- Two divisibility lemmas in commutative rings. -/

/-- If the cube of an element `a` of a domain is divisible by `π ^ (3 * k)`, where `π` is prime,
  then `a` is divisible by `π ^ k`. -/
lemma tw4A1_pow_dvd_of_pow_dvd_cube {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ : Prime π) (k : ℕ) (a : R) (h : π ^ (3 * k) ∣ a ^ 3) : π ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ : π ∣ a :=
      hπ.dvd_of_dvd_pow ((dvd_pow_self π (by omega)).trans h)
    obtain ⟨c, hc⟩ := h
    have hb : π ^ (3 * k) ∣ b ^ 3 := by
      refine ⟨c, mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) ?_⟩
      rw [← mul_pow, hc]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih b hb)

/-- In a commutative ring in which the prime number `p` is not a unit, an integer that is
  divisible by `p` in the ring is divisible by `p` in the integers: otherwise it would be
  coprime to `p`, and `p` would divide `1` in the ring. -/
lemma tw4A1_dvd_of_intCast {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hπ : ¬ IsUnit ((p : ℕ) : R)) (n : ℤ) (h : ((p : ℕ) : R) ∣ (n : R)) : (p : ℤ) ∣ n := by
  by_contra hn
  obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  refine hπ (isUnit_of_dvd_one ?_)
  have e := congrArg (Int.cast : ℤ → R) hxy
  push_cast at e
  rw [← e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)

end tw4A1_Divisibility

section tw4A1_MinimalInvariance

/- Minimality of the equation y^2 = x^3 + a x over a discrete valuation ring with a uniformizer
  that does not divide 2. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A generator of the maximal ideal of a discrete valuation ring is not a unit. -/
lemma tw4A1_not_isUnit {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    ¬ IsUnit π := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hπ]
  exact Ideal.mem_span_singleton_self π

/-- A generator of the maximal ideal of a discrete valuation ring is not zero. -/
lemma tw4A1_ne_zero {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : π ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [hπ, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- A generator of the maximal ideal of a discrete valuation ring is prime. -/
lemma tw4A1_prime {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : Prime π := by
  rw [← Ideal.span_singleton_prime (tw4A1_ne_zero hπ), ← hπ]
  infer_instance

/-- The Weierstrass equation `y ^ 2 = x ^ 3 + a x` over a discrete valuation ring with a
  uniformizer `π` that does not divide `2` is minimal as soon as `a` is not divisible by `π ^ 4`,
  and if `π` divides `a`, the valuations of its discriminant `-64 a ^ 3` and of its invariant
  `c₄ = -48 a` are smaller than `1`. Indeed a variable change with parameter `u` to another
  integral equation with a discriminant of smaller order would have `u` of positive order, and
  the new discriminant times `u ^ 12` would be `-64 a ^ 3`, so that `π ^ 12` would divide
  `64 a ^ 3`, hence `a ^ 3`, and `π ^ 4` would divide `a`. -/
theorem tw4A1_isMinimal_of_uniformizer {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (h2 : ¬ π ∣ 2) (a : R)
    (hπa : π ∣ a) (ha : ¬ π ^ 4 ∣ a) :
    IsMinimal R ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have hπp : Prime π := tw4A1_prime hπ
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, a, 0⟩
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
      rw [hπ, Ideal.mem_span_singleton] at hrm
      obtain ⟨r', rfl⟩ := hrm
      have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (π * r') = 1 := by
        rw [hr]
        exact Units.inv_mul C.u
      have hΔ₁ : W₁.Δ * (π * r') ^ 12 = -64 * a ^ 3 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h64 : ¬ π ∣ (64 : R) := by
        have h : (64 : R) = 2 ^ 6 := by norm_num
        rw [h]
        exact fun hd => h2 (hπp.dvd_of_dvd_pow hd)
      have h12 : π ^ (3 * 4) ∣ a ^ 3 :=
        hπp.pow_dvd_of_dvd_mul_left 12 h64 ⟨-(W₁.Δ * r' ^ 12), by linear_combination hΔ₁⟩
      exact ha (tw4A1_pow_dvd_of_pow_dvd_cube hπp 4 a h12)
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -64 * a ^ 3 ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (dvd_pow hπa (by norm_num)) _
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -48 * a ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left hπa _

/-- In a discrete valuation ring with uniformizer the prime number `p`, an integer that is
  divisible by `p ^ k` in the ring is divisible by `p ^ k` in the integers. -/
lemma tw4A1_pow_dvd_of_intCast {p : ℕ} (hp : p.Prime)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)}) (k : ℕ) (n : ℤ)
    (h : ((p : ℕ) : R) ^ k ∣ (n : R)) : (p : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : (p : ℤ) ∣ n :=
      tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) n
        ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    obtain ⟨d, hd⟩ := h
    have hm : ((p : ℕ) : R) ^ k ∣ (m : R) := by
      refine ⟨d, mul_left_cancel₀ (tw4A1_ne_zero hπ) ?_⟩
      have e : ((p : ℕ) : R) * (m : R) = (((p : ℤ) * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih m hm)

end tw4A1_MinimalInvariance

section tw4A1_Rationals

/- The place of an odd prime p of the rationals. -/

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The local polynomial at an odd prime `p` of the curve `y ^ 2 = x ^ 3 + a x` over the
  rationals, where `a` is an integer that is divisible by `p` and not by `p ^ 4`, is `1`: the
  reduction is additive. -/
theorem tw4A1_localPolynomial (a : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : (p : ℤ) ∣ a) (hp4 : ¬ (p : ℤ) ^ 4 ∣ a) :
    ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
  have hπ : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((p : ℕ) : v.adicCompletionIntegers ℚ)} :=
    OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨p, hp⟩
  have h2 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣ 2 := by
    intro h
    have h' : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
        ((2 : ℤ) : v.adicCompletionIntegers ℚ) := by
      rwa [Int.cast_ofNat]
    have h3 : (p : ℤ) ∣ 2 := tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) 2 h'
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hπa : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
      ((a : ℤ) : v.adicCompletionIntegers ℚ) := by
    have h := Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) _ _ hpa
    rwa [Int.cast_natCast] at h
  have hπ4 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ^ 4 ∣
      ((a : ℤ) : v.adicCompletionIntegers ℚ) :=
    fun h => hp4 (tw4A1_pow_dvd_of_intCast hp hπ 4 a h)
  obtain ⟨hmin, hΔ, hc₄⟩ := tw4A1_isMinimal_of_uniformizer (R := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) hπ h2 (a : v.adicCompletionIntegers ℚ) hπa hπ4
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp4 (dvd_zero _)
  have hE : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    have hΔ' : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).Δ = -64 * (a : ℚ) ^ 3 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [WeierstrassCurve.isElliptic_iff, hΔ', isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast ha0))
  have hell : ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  refine OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄ 1 ?_
  rw [one_smul]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]

end tw4A1_Rationals

/- The package theorem. The local power series at the place of p is the inverse of the local
  polynomial 1, that is 1, and the coefficient of the L-function at p ^ (j + 1) is its
  coefficient of index j + 1. -/

theorem LFunction_prime_pow_of_additive (a : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : (p : ℤ) ∣ a) (hp4 : ¬ (p : ℤ) ^ 4 ∣ a) (j : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction (p ^ (j + 1)) = 0 := by
  have h := OMACM2.cm2F_LFunction_prime_pow (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ)
    ⟨p, hp⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [tw4A1_localPolynomial a p hp hp2 hpa hp4, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end OMATW

end tw4A1_piece

section tw4A2_piece

namespace OMATW





/-! Package A2: the coefficients of the L-function of the twisted curve `y² = x³ - D n² x`, for a
divisor `D` of `8` (that is `D = ±1, ±2, ±4, ±8`) and an odd squarefree integer `n`.

Write `a = -(D n²)`, so that the curve is `y² = x³ + a x`, with the integral model
`⟨0, 0, 0, a, 0⟩` of discriminant `-64 a³ = 64 D³ n⁶`. Both sides of `LFunction_ETw` are
multiplicative arithmetic functions, so they are compared at the prime powers `p ^ i`:

* `p = 2`: both sides vanish at `2 ^ (j + 1)` (`OMACM8.cm8P2b_LFunction_two_pow`, as `16 ∤ a`).
* `p` odd, `p ∣ n`: both sides vanish at `p ^ (j + 1)` (`LFunction_prime_pow_of_additive` of
  package A1, as `p ∣ a` and `p ^ 4 ∤ a`; the Jacobi symbol of `n` vanishes at the powers of `p`).
* `p` odd, `p ∤ n`: `p` does not divide the discriminant, so `OMAAE.bridge` gives the coefficient
  at `p` as `p + 1 - N (D n²)`, where `N d` is the number of points of `y² = x³ - d x` modulo `p`,
  and the recursion at the powers of `p`. The comparison of the traces
  `p + 1 - N (D n²) = jacobiSym n p * (p + 1 - N D)` is `tw4A2_trace_twist`: both sides vanish if
  `p % 4 = 3`, and if `p % 4 = 1` it follows from `OMACM8.cm8CntA_trace_eq_mul`, because
  `(-(D n²)) ^ e = n ^ (2 e) * (-D) ^ e` with `e = (p - 1) / 4` and `n ^ (2 e) = n ^ (p / 2)` is
  the Legendre symbol of `n` modulo `p` (Euler's criterion).

The general statement is `tw4A2_LFunction_ETw_of`, which takes the facts about the coefficients
`c` of the base curve `y² = x³ - D x` as hypotheses; it is then applied to the eight curves.
All helper statements carry the tag `tw4A2_` in their names. -/

/-! ### Arithmetic of the coefficient `-(D n²)` -/

/-- An odd prime does not divide a divisor of `8`. -/
theorem tw4A2_not_dvd_of_dvd_eight {D : ℤ} (hD : D ∣ 8) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ D := by
  intro h
  exact OMACM8.not_dvd_two_pow hp hp2 (d := 8) 3 (Or.inl (by norm_num)) (h.trans hD)

/-- A divisor of `8` is not zero. -/
theorem tw4A2_ne_zero_of_dvd_eight {D : ℤ} (hD : D ∣ 8) : D ≠ 0 := by
  rintro rfl
  rw [zero_dvd_iff] at hD
  norm_num at hD

/-- `16` does not divide `-(D n²)` for a divisor `D` of `8` and an odd integer `n`. -/
theorem tw4A2_not_sixteen_dvd {D n : ℤ} (hD : D ∣ 8) (hodd : Odd n) :
    ¬ (16 : ℤ) ∣ -(D * n ^ 2) := by
  intro h
  rw [dvd_neg] at h
  have h1 : (8 : ℤ) * 2 ∣ 8 * n ^ 2 := by
    have h16 : (8 : ℤ) * 2 = 16 := by norm_num
    rw [h16]
    exact h.trans (mul_dvd_mul_right hD _)
  have h2 : (2 : ℤ) ∣ n ^ 2 := (mul_dvd_mul_iff_left (by norm_num)).mp h1
  have h3 : (2 : ℤ) ∣ n := Int.prime_two.dvd_of_dvd_pow h2
  exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h3)

/-- The fourth power of an odd prime does not divide `-(D n²)` for a divisor `D` of `8` and a
squarefree integer `n`. -/
theorem tw4A2_not_pow_four_dvd {D n : ℤ} (hD : D ∣ 8) (hn : Squarefree n) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ^ 4 ∣ -(D * n ^ 2) := by
  intro h
  rw [dvd_neg] at h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ^ 4 ∣ n ^ 2 :=
    hpZ.pow_dvd_of_dvd_mul_left 4 (tw4A2_not_dvd_of_dvd_eight hD hp hp2) h
  have h2 : ((p : ℤ) ^ 2) ^ 2 ∣ n ^ 2 := by rwa [← pow_mul]
  have h3 : (p : ℤ) ^ 2 ∣ n := (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  rw [pow_two] at h3
  exact hpZ.not_isUnit (hn _ h3)

/-- An integer that is not divisible by `p` is nonzero in `ZMod p`. -/
theorem tw4A2_intCast_ne_zero {p : ℕ} {d : ℤ} (h : ¬ (p : ℤ) ∣ d) : ((d : ℤ) : ZMod p) ≠ 0 :=
  fun h0 ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)

/-! ### The integral model `y² = x³ + a x` -/

/-- The discriminant of `y² = x³ + a x`. -/
theorem tw4A2_Δ (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ = -64 * a ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- The integral model over the rationals: the curve literals differ by a cast. -/
theorem tw4A2_map_eq (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  ext
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact eq_intCast (Int.castRingHom ℚ) a
  · exact map_zero (Int.castRingHom ℚ)

/-- The curve `y² = x³ + a x` is elliptic for `a ≠ 0`. -/
theorem tw4A2_isElliptic (a : ℤ) (ha : a ≠ 0) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [← tw4A2_map_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
    isUnit_iff_ne_zero, tw4A2_Δ, eq_intCast, Int.cast_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)

/-- An odd prime that does not divide `n` does not divide the discriminant of the integral model
of `y² = x³ - D n² x`, for a divisor `D` of `8`. -/
theorem tw4A2_not_dvd_Δ {D n : ℤ} (hD : D ∣ 8) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : ¬ (p : ℤ) ∣ n) :
    ¬ (p : ℤ) ∣ (⟨0, 0, 0, -(D * n ^ 2), 0⟩ : WeierstrassCurve ℤ).Δ := by
  rw [tw4A2_Δ]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  rcases hpZ.dvd_or_dvd h with h | h
  · exact OMACM8.not_dvd_two_pow hp hp2 (d := -64) 6 (Or.inr (by norm_num)) h
  · have h1 := hpZ.dvd_of_dvd_pow h
    rw [dvd_neg] at h1
    rcases hpZ.dvd_or_dvd h1 with h2 | h2
    · exact tw4A2_not_dvd_of_dvd_eight hD hp hp2 h2
    · exact hpn (hpZ.dvd_of_dvd_pow h2)

/-! ### The Jacobi symbol at a prime -/

/-- The Jacobi symbol of `n` at a prime not dividing `n` is a sign. -/
theorem tw4A2_jacobiSym_eq_or (p : ℕ) [Fact p.Prime] (n : ℤ) (hn : ((n : ℤ) : ZMod p) ≠ 0) :
    jacobiSym n p = 1 ∨ jacobiSym n p = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p hn

/-- The Jacobi symbol of `n` at a prime dividing `n` vanishes. -/
theorem tw4A2_jacobiSym_eq_zero (p : ℕ) [Fact p.Prime] (n : ℤ) (h : (p : ℤ) ∣ n) :
    jacobiSym n p = 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr h

/-- Euler's criterion: the Jacobi symbol of `n` at a prime `p` with `p % 4 = 1` is
`n ^ (2 * e)` in `ZMod p`, with `e = (p - 1) / 4`. -/
theorem tw4A2_jacobiSym_cast (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (n : ℤ) :
    ((jacobiSym n p : ℤ) : ZMod p) = ((n : ℤ) : ZMod p) ^ (2 * ((p - 1) / 4)) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  congr 1
  omega

/-! ### The trace of Frobenius of the twisted curve -/

/-- The trace of Frobenius of `y² = x³ - D n² x` modulo an odd prime `p` not dividing `D n` is the
Jacobi symbol of `n` at `p` times the trace of Frobenius of `y² = x³ - D x`. -/
theorem tw4A2_trace_twist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D n : ℤ)
    (hD : ((D : ℤ) : ZMod p) ≠ 0) (hn : ((n : ℤ) : ZMod p) ≠ 0) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(D * n ^ 2), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      jacobiSym n p * ((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -D, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hDn : (((D * n ^ 2 : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul, Int.cast_pow]
    exact mul_ne_zero hD (pow_ne_zero 2 hn)
  rcases OMACM8.cm8CntA_mod_four p hp2 with hp | hp
  · -- `p % 4 = 1`: `(-(D n²)) ^ e = n ^ (2 e) * (-D) ^ e`
    refine OMACM8.cm8CntA_trace_eq_mul p hp (D * n ^ 2) D hDn hD (jacobiSym n p)
      (tw4A2_jacobiSym_eq_or p n hn) ?_
    rw [tw4A2_jacobiSym_cast p hp n, Int.cast_mul, Int.cast_pow, pow_mul, ← mul_pow]
    congr 1
    ring
  · -- `p % 4 = 3`: both curves have `p + 1` points
    rw [(OMACM8.cm8CntA_card_point_gen p hp2 (D * n ^ 2) hDn).1 hp,
      (OMACM8.cm8CntA_card_point_gen p hp2 D hD).1 hp]
    ring

/-! ### The general statement -/

/-- The coefficients of the L-function of `y² = x³ - D n² x`, for a divisor `D` of `8` and an odd
squarefree integer `n`, are the twists by the Jacobi symbol of `n` of the coefficients `c` of the
L-function of `y² = x³ - D x`: the facts about `c` that are used are its multiplicativity, its
vanishing at the powers of `2`, the recursion at the powers of an odd prime, and its value at an
odd prime `p` as the trace of Frobenius of `y² = x³ - D x` modulo `p`. -/
theorem tw4A2_LFunction_ETw_of (D : ℤ) (hD : D ∣ 8) (c : ℕ → ℤ) (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cmul : ∀ {m n : ℕ}, m.Coprime n → c (m * n) = c m * c n)
    (c2 : ∀ j : ℕ, c (2 ^ (j + 1)) = 0)
    (crec : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ j : ℕ,
      c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - (p : ℤ) * c (p ^ j))
    (hbase : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -D, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = c p)
    (n : ℤ) (hn : Squarefree n) (hodd : Odd n) (m : ℕ) :
    (ETw D n).LFunction m = jacobiSym n m * c m := by
  have ha0 : -(D * n ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (tw4A2_ne_zero_of_dvd_eight hD) (pow_ne_zero 2 hn.ne_zero))
  haveI hE : (ETw D n).IsElliptic := tw4A2_isElliptic _ ha0
  have hmult := OMAHecke.isMultiplicative_LFunction (ETw D n : WeierstrassCurve ℚ)
  have g0 : jacobiSym n 0 * c 0 = 0 := by rw [c0, mul_zero]
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨fun k ↦ jacobiSym n k * c k, g0⟩ : ArithmeticFunction ℤ) := by
    refine ⟨?_, fun {m₁ m₂} h ↦ ?_⟩
    · show jacobiSym n 1 * c 1 = 1
      rw [jacobiSym.one_right, c1, one_mul]
    · show jacobiSym n (m₁ * m₂) * c (m₁ * m₂) =
        jacobiSym n m₁ * c m₁ * (jacobiSym n m₂ * c m₂)
      rcases Nat.eq_zero_or_pos m₁ with rfl | h1
      · rw [zero_mul, c0, mul_zero, zero_mul]
      rcases Nat.eq_zero_or_pos m₂ with rfl | h2
      · rw [mul_zero, c0, mul_zero, mul_zero]
      rw [jacobiSym.mul_right' n h1.ne' h2.ne', cmul h]
      ring
  have key : ((ETw D n).LFunction : ArithmeticFunction ℤ) =
      ⟨fun k ↦ jacobiSym n k * c k, g0⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show (ETw D n).LFunction (p ^ i) = jacobiSym n (p ^ i) * c (p ^ i)
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hp2 : p = 2
    · -- the prime `2`
      subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
      · rw [c2, mul_zero]
        exact OMACM8.cm8P2b_LFunction_two_pow _ (tw4A2_not_sixteen_dvd hD hodd) j
    · by_cases hpn : (p : ℤ) ∣ n
      · -- an odd prime dividing `n`: additive reduction
        rcases i with _ | j
        · rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
        · rw [jacobiSym.pow_right, tw4A2_jacobiSym_eq_zero p n hpn, zero_pow (Nat.succ_ne_zero j),
            zero_mul]
          exact LFunction_prime_pow_of_additive _ p hpp hp2
            (dvd_neg.mpr (Dvd.dvd.mul_left (dvd_pow hpn two_ne_zero) D))
            (tw4A2_not_pow_four_dvd hD hn hpp hp2) j
      · -- an odd prime not dividing `n`: good reduction
        have hb := OMAAE.bridge (ETw D n) ⟨0, 0, 0, -(D * n ^ 2), 0⟩ 1
          (by rw [one_smul, tw4A2_map_eq]) p hpp (tw4A2_not_dvd_Δ hD hpp hp2 hpn)
        have hnp : ((n : ℤ) : ZMod p) ≠ 0 := tw4A2_intCast_ne_zero hpn
        have hDp : ((D : ℤ) : ZMod p) ≠ 0 :=
          tw4A2_intCast_ne_zero (tw4A2_not_dvd_of_dvd_eight hD hpp hp2)
        have hJ2 : jacobiSym n p * jacobiSym n p = 1 := by
          rcases tw4A2_jacobiSym_eq_or p n hnp with h | h <;> rw [h] <;> norm_num
        have h1 : (ETw D n).LFunction p = jacobiSym n p * c p := by
          rw [hb.1, tw4A2_trace_twist p hp2 D n hDp hnp, hbase p hp2]
        induction i using Nat.twoStepInduction with
        | zero => rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
        | one => rw [pow_one, h1]
        | more j ih0 ih1 =>
          rw [hb.2 j, crec hpp hp2 j, ih0, ih1, h1, jacobiSym.pow_right, jacobiSym.pow_right,
            jacobiSym.pow_right]
          linear_combination ((p : ℤ) * jacobiSym n p ^ j * c (p ^ j)) * hJ2
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f m) key

/-! ### The eight base curves -/

/-- The coefficients for `D = 4`. -/
theorem tw4A2_baseCoeff_four : baseCoeff 4 = OMACM.cmCoeff := by
  unfold baseCoeff
  rw [if_pos (Or.inl rfl)]

/-- The coefficients for `D = -1`. -/
theorem tw4A2_baseCoeff_neg_one : baseCoeff (-1) = OMACM.cmCoeff := by
  unfold baseCoeff
  rw [if_pos (Or.inr rfl)]

/-- The coefficients for `D = 1`. -/
theorem tw4A2_baseCoeff_one : baseCoeff 1 = OMACM8.cmTw := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_pos (Or.inl rfl)]

/-- The coefficients for `D = -4`. -/
theorem tw4A2_baseCoeff_neg_four : baseCoeff (-4) = OMACM8.cmTw := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_pos (Or.inr rfl)]

/-- The coefficients for `D = 2`. -/
theorem tw4A2_baseCoeff_two : baseCoeff 2 = OMACM2.cm2Coeff := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (Or.inl rfl)]

/-- The coefficients for `D = -8`. -/
theorem tw4A2_baseCoeff_neg_eight : baseCoeff (-8) = OMACM2.cm2Coeff := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (Or.inr rfl)]

/-- The coefficients for `D = -2`. -/
theorem tw4A2_baseCoeff_neg_two : baseCoeff (-2) = OMACM8.cm2Tw := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

/-- The coefficients for `D = 8`. -/
theorem tw4A2_baseCoeff_eight : baseCoeff 8 = OMACM8.cm2Tw := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

/-- The trace of Frobenius of `y² = x³ - 4 x` at an odd prime. -/
theorem tw4A2_base_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM.cmCoeff p :=
  OMACM8.trace_W4 p hp2

/-- The trace of Frobenius of `y² = x³ + x` at an odd prime. -/
theorem tw4A2_base_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(-1), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM.cmCoeff p := by
  rw [neg_neg, ← OMACM8.trace_W4 p hp2]
  exact congrArg (fun x : ℤ ↦ (p : ℤ) + 1 - x) (OMACM8.card_point_Wn1 p hp2)

/-- The trace of Frobenius of `y² = x³ - x` at an odd prime. -/
theorem tw4A2_base_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM8.cmTw p := by
  have h := OMACM8.card_point_W1 p hp2
  rw [OMACM8.trace_W4 p hp2] at h
  exact h

/-- The trace of Frobenius of `y² = x³ + 4 x` at an odd prime. -/
theorem tw4A2_base_neg_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(-4), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM8.cmTw p := by
  have h := OMACM8.card_point_Wn4 p hp2
  rw [OMACM8.trace_W4 p hp2] at h
  rw [neg_neg]
  exact h

/-- The trace of Frobenius of `y² = x³ - 2 x` at an odd prime. -/
theorem tw4A2_base_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM2.cm2Coeff p :=
  OMACM8.trace_W2 p hp2

/-- The trace of Frobenius of `y² = x³ + 8 x` at an odd prime. -/
theorem tw4A2_base_neg_eight (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(-8), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM2.cm2Coeff p := by
  rw [neg_neg, ← OMACM8.trace_W2 p hp2]
  exact congrArg (fun x : ℤ ↦ (p : ℤ) + 1 - x) (OMACM8.card_point_Wn8 p hp2)

/-- The trace of Frobenius of `y² = x³ + 2 x` at an odd prime. -/
theorem tw4A2_base_neg_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(-2), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM8.cm2Tw p := by
  have h := OMACM8.card_point_Wn2 p hp2
  rw [OMACM8.trace_W2 p hp2] at h
  rw [neg_neg]
  exact h

/-- The trace of Frobenius of `y² = x³ - 8 x` at an odd prime. -/
theorem tw4A2_base_eight (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -8, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM8.cm2Tw p := by
  have h := OMACM8.card_point_W8 p hp2
  rw [OMACM8.trace_W2 p hp2] at h
  exact h

/-! ### The package theorem -/

theorem LFunction_ETw (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) (n : ℤ)
    (hn : Squarefree n) (hodd : Odd n) (m : ℕ) : (ETw D n).LFunction m = twCoeff D n m := by
  unfold twCoeff
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [tw4A2_baseCoeff_one]
    exact tw4A2_LFunction_ETw_of 1 (by norm_num) OMACM8.cmTw OMACM8.cmTw_zero OMACM8.cmTw_one
      (fun h ↦ OMACM8.cmTw_mul h) OMACM8.cmTw_two_pow
      (fun hp hp2 j ↦ OMACM8.cmTw_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_one p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_neg_one]
    exact tw4A2_LFunction_ETw_of (-1) (by norm_num) OMACM.cmCoeff OMACM.cmCoeff_zero
      OMACM.cmCoeff_one (fun h ↦ OMACM.cmCoeff_mul h) OMACM.cmCoeff_two_pow
      (fun hp hp2 j ↦ OMACM.cmCoeff_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_neg_one p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_two]
    exact tw4A2_LFunction_ETw_of 2 (by norm_num) OMACM2.cm2Coeff OMACM2.cm2Coeff_zero
      OMACM2.cm2Coeff_one (fun h ↦ OMACM2.cm2Coeff_mul h) OMACM2.cm2Coeff_two_pow
      (fun hp hp2 j ↦ OMACM2.cm2Coeff_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_two p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_neg_two]
    exact tw4A2_LFunction_ETw_of (-2) (by norm_num) OMACM8.cm2Tw OMACM8.cm2Tw_zero
      OMACM8.cm2Tw_one (fun h ↦ OMACM8.cm2Tw_mul h) OMACM8.cm2Tw_two_pow
      (fun hp hp2 j ↦ OMACM8.cm2Tw_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_neg_two p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_four]
    exact tw4A2_LFunction_ETw_of 4 (by norm_num) OMACM.cmCoeff OMACM.cmCoeff_zero
      OMACM.cmCoeff_one (fun h ↦ OMACM.cmCoeff_mul h) OMACM.cmCoeff_two_pow
      (fun hp hp2 j ↦ OMACM.cmCoeff_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_four p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_neg_four]
    exact tw4A2_LFunction_ETw_of (-4) (by norm_num) OMACM8.cmTw OMACM8.cmTw_zero OMACM8.cmTw_one
      (fun h ↦ OMACM8.cmTw_mul h) OMACM8.cmTw_two_pow
      (fun hp hp2 j ↦ OMACM8.cmTw_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_neg_four p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_eight]
    exact tw4A2_LFunction_ETw_of 8 (by norm_num) OMACM8.cm2Tw OMACM8.cm2Tw_zero
      OMACM8.cm2Tw_one (fun h ↦ OMACM8.cm2Tw_mul h) OMACM8.cm2Tw_two_pow
      (fun hp hp2 j ↦ OMACM8.cm2Tw_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_eight p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_neg_eight]
    exact tw4A2_LFunction_ETw_of (-8) (by norm_num) OMACM2.cm2Coeff OMACM2.cm2Coeff_zero
      OMACM2.cm2Coeff_one (fun h ↦ OMACM2.cm2Coeff_mul h) OMACM2.cm2Coeff_two_pow
      (fun hp hp2 j ↦ OMACM2.cm2Coeff_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_neg_eight p hp2) n hn hodd m

end OMATW

end tw4A2_piece

section tw4REP_piece

namespace OMATW





/-! Package REP: the twisted coefficients `twCoeff D n m = jacobiSym n m * baseCoeff D m` are
lattice sums with periodic weights (`twCoeff_eq_latticeCoeff`), of period `8 * n.natAbs`.

* Each of the four base sequences is the sum over the pairs `(a, b)` with `a ^ 2 + b ^ 2 = m`,
  `a ≡ 1 (mod 4)` and `b` even of `wa b * a + wb b * b`, for two functions `wa` and `wb` of `b`
  modulo `8` (the sum is `tw4REP_sum wa wb m`, the property of the sequence is `tw4REP_IsBase`):
  - for `OMACM.cmCoeff` the two functions are `1` and `0` (`tw4REP_isBase_cmCoeff`);
  - for `OMACM2.cm2Coeff` they are `tw4REP_wa` and `tw4REP_wb`, because
    `OMACM2.cm2Weight a b = tw4REP_wa b * a + tw4REP_wb b * b` (`tw4REP_cm2Weight`,
    `tw4REP_isBase_cm2Coeff`);
  - at such a pair `a ^ 2 + b ^ 2` is `1 + b ^ 2` modulo `8`, so that `OMACM8.chi8Z (a ^ 2 + b ^ 2)`
    is `tw4REP_chi b`, which is `1` if `4` divides `b` and `-1` otherwise (`tw4REP_chi8Z`). Hence
    the twist by `OMACM8.chi8Z` of such a sequence is again such a sequence, the two functions
    being multiplied by `tw4REP_chi` (`tw4REP_twist`, `tw4REP_isBase_twist`): this gives
    `OMACM8.cmTw` and `OMACM8.cm2Tw`.
* On the circle `a ^ 2 + b ^ 2 = m` the Jacobi symbol `jacobiSym n m` is the Jacobi symbol of `n`
  at `(a ^ 2 + b ^ 2).toNat`. Moving it and the two congruence conditions into the weights, the
  product `jacobiSym n m * tw4REP_sum wa wb m` becomes the lattice sum of the weights
  `tw4REP_phi n wa` and `tw4REP_phi n wb` (`tw4REP_latticeCoeff`), where `tw4REP_phi n w a b` is
  `w b * jacobiSym n (a ^ 2 + b ^ 2).toNat` if `a ≡ 1 (mod 4)` and `b` is even, and `0` otherwise.
* The weight `tw4REP_phi n w` is periodic of period `8 * n.natAbs` (`tw4REP_isPeriodic2`): the
  congruence conditions and `w b` only depend on `a` modulo `4` and `b` modulo `8`; where the
  conditions hold `a ^ 2 + b ^ 2` is odd (`tw4REP_odd`), a translation of `a` or `b` by
  `8 * n.natAbs` changes it by a multiple of `4 * n.natAbs`, and the Jacobi symbol of `n` at an
  odd number only depends on that number modulo `4 * n.natAbs` (`jacobiSym.mod_right`,
  `tw4REP_jacobiSym_congr`, `tw4REP_jacobiSym_toNat_congr`). -/

/-! #### Sums over the pairs with `a ≡ 1 (mod 4)` and `b` even -/

/-- The sum over the pairs `(a, b)` with `a ^ 2 + b ^ 2 = m`, `a ≡ 1 (mod 4)` and `b` even of
`wa b * a + wb b * b`. -/
noncomputable def tw4REP_sum (wa wb : ℤ → ℤ) (m : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0),
      (wa v.2 * v.1 + wb v.2 * v.2)

/-- The sequences to which the argument applies: the sequences `m ↦ tw4REP_sum wa wb m` for two
functions `wa` and `wb` that only depend on their argument modulo `8`. -/
def tw4REP_IsBase (c : ℕ → ℤ) : Prop :=
  ∃ wa wb : ℤ → ℤ, (∀ b k : ℤ, wa (b + 8 * k) = wa b) ∧ (∀ b k : ℤ, wb (b + 8 * k) = wb b) ∧
    ∀ m : ℕ, c m = tw4REP_sum wa wb m

/-- The value of `OMACM8.chi8Z (a ^ 2 + b ^ 2)` for `a ≡ 1 (mod 4)` and `b` even. -/
def tw4REP_chi (b : ℤ) : ℤ := if b % 4 = 0 then 1 else -1

/-- The coefficient of `a` in `OMACM2.cm2Weight a b`. -/
def tw4REP_wa (b : ℤ) : ℤ := if b % 8 = 0 then 1 else if b % 8 = 4 then -1 else 0

/-- The coefficient of `b` in `OMACM2.cm2Weight a b`. -/
def tw4REP_wb (b : ℤ) : ℤ :=
  if b % 8 = 0 then 0 else if b % 8 = 4 then 0 else if b % 8 = 2 then -1 else 1

/-- `tw4REP_chi b` only depends on `b` modulo `8` (in fact modulo `4`). -/
lemma tw4REP_chi_add (b k : ℤ) : tw4REP_chi (b + 8 * k) = tw4REP_chi b := by
  unfold tw4REP_chi
  have h : (b + 8 * k) % 4 = b % 4 := by omega
  rw [h]

/-- `tw4REP_wa b` only depends on `b` modulo `8`. -/
lemma tw4REP_wa_add (b k : ℤ) : tw4REP_wa (b + 8 * k) = tw4REP_wa b := by
  unfold tw4REP_wa
  have h : (b + 8 * k) % 8 = b % 8 := by omega
  rw [h]

/-- `tw4REP_wb b` only depends on `b` modulo `8`. -/
lemma tw4REP_wb_add (b k : ℤ) : tw4REP_wb (b + 8 * k) = tw4REP_wb b := by
  unfold tw4REP_wb
  have h : (b + 8 * k) % 8 = b % 8 := by omega
  rw [h]

/-! #### The four base sequences -/

/-- `OMACM.cmCoeff` is the sum of `1 * a + 0 * b`. -/
lemma tw4REP_cmCoeff (m : ℕ) : OMACM.cmCoeff m = tw4REP_sum (fun _ ↦ 1) (fun _ ↦ 0) m := by
  unfold OMACM.cmCoeff tw4REP_sum
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change v.1 = 1 * v.1 + 0 * v.2
  ring

/-- The sequence `OMACM.cmCoeff` (the curves `D = 4` and `D = -1`) is of the type
`tw4REP_IsBase`. -/
lemma tw4REP_isBase_cmCoeff : tw4REP_IsBase OMACM.cmCoeff :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, tw4REP_cmCoeff⟩

/-- The weight `OMACM2.cm2Weight a b` is linear in `(a, b)`, with coefficients that are functions
of `b` modulo `8`. -/
lemma tw4REP_cm2Weight (a b : ℤ) :
    OMACM2.cm2Weight a b = tw4REP_wa b * a + tw4REP_wb b * b := by
  unfold OMACM2.cm2Weight tw4REP_wa tw4REP_wb
  split_ifs <;> ring

/-- `OMACM2.cm2Coeff` is the sum of `tw4REP_wa b * a + tw4REP_wb b * b`. -/
lemma tw4REP_cm2Coeff (m : ℕ) : OMACM2.cm2Coeff m = tw4REP_sum tw4REP_wa tw4REP_wb m := by
  unfold OMACM2.cm2Coeff tw4REP_sum
  exact Finset.sum_congr rfl fun v _ ↦ tw4REP_cm2Weight v.1 v.2

/-- The sequence `OMACM2.cm2Coeff` (the curves `D = 2` and `D = -8`) is of the type
`tw4REP_IsBase`. -/
lemma tw4REP_isBase_cm2Coeff : tw4REP_IsBase OMACM2.cm2Coeff :=
  ⟨tw4REP_wa, tw4REP_wb, tw4REP_wa_add, tw4REP_wb_add, tw4REP_cm2Coeff⟩

/-- For `a ≡ 1 (mod 4)` and `b` even, `a ^ 2 + b ^ 2` is `1` modulo `8` if `4` divides `b` and `5`
modulo `8` otherwise, so that the character `OMACM8.chi8Z` takes the value `tw4REP_chi b`. -/
lemma tw4REP_chi8Z {a b : ℤ} {m : ℕ} (h : a ^ 2 + b ^ 2 = m) (ha : a % 4 = 1) (hb : b % 2 = 0) :
    OMACM8.chi8Z m = tw4REP_chi b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  unfold OMACM8.chi8Z tw4REP_chi
  by_cases hj : (2 * j) % 4 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2) + 1 := by
      rw [← h]
      ring
    rw [if_pos hj, if_pos (Or.inl (by omega))]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2 + 2 * i) + 5 := by
      rw [← h]
      ring
    rw [if_neg hj, if_neg (by omega), if_pos (Or.inr (by omega))]

/-- The twist by `OMACM8.chi8Z` multiplies the two coefficient functions by `tw4REP_chi`. -/
lemma tw4REP_twist (wa wb : ℤ → ℤ) (m : ℕ) :
    OMACM8.chi8Z m * tw4REP_sum wa wb m =
      tw4REP_sum (fun b ↦ tw4REP_chi b * wa b) (fun b ↦ tw4REP_chi b * wb b) m := by
  unfold tw4REP_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv
  rw [tw4REP_chi8Z hv.2.1 hv.2.2.1 hv.2.2.2]
  ring

/-- The twist by `OMACM8.chi8Z` of a sequence of the type `tw4REP_IsBase` is of the same type. -/
lemma tw4REP_isBase_twist {c : ℕ → ℤ} (hc : tw4REP_IsBase c) :
    tw4REP_IsBase (fun m ↦ OMACM8.chi8Z m * c m) := by
  obtain ⟨wa, wb, hwa, hwb, h⟩ := hc
  refine ⟨fun b ↦ tw4REP_chi b * wa b, fun b ↦ tw4REP_chi b * wb b, fun b k ↦ ?_, fun b k ↦ ?_,
    fun m ↦ ?_⟩
  · change tw4REP_chi (b + 8 * k) * wa (b + 8 * k) = tw4REP_chi b * wa b
    rw [tw4REP_chi_add, hwa]
  · change tw4REP_chi (b + 8 * k) * wb (b + 8 * k) = tw4REP_chi b * wb b
    rw [tw4REP_chi_add, hwb]
  · change OMACM8.chi8Z m * c m = _
    rw [h m, tw4REP_twist]

/-- The sequence `OMACM8.cmTw` (the curves `D = 1` and `D = -4`) is of the type `tw4REP_IsBase`. -/
lemma tw4REP_isBase_cmTw : tw4REP_IsBase OMACM8.cmTw :=
  tw4REP_isBase_twist tw4REP_isBase_cmCoeff

/-- The sequence `OMACM8.cm2Tw` (the curves `D = -2` and `D = 8`) is of the type
`tw4REP_IsBase`. -/
lemma tw4REP_isBase_cm2Tw : tw4REP_IsBase OMACM8.cm2Tw :=
  tw4REP_isBase_twist tw4REP_isBase_cm2Coeff

/-- Each of the eight sequences `baseCoeff D` is a sum over the pairs `(a, b)` with
`a ≡ 1 (mod 4)` and `b` even of a weight `wa b * a + wb b * b`. -/
lemma tw4REP_isBase_baseCoeff (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) :
    tw4REP_IsBase (baseCoeff D) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : baseCoeff 1 = OMACM8.cmTw := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cmTw
  · have e : baseCoeff (-1) = OMACM.cmCoeff := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cmCoeff
  · have e : baseCoeff 2 = OMACM2.cm2Coeff := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cm2Coeff
  · have e : baseCoeff (-2) = OMACM8.cm2Tw := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cm2Tw
  · have e : baseCoeff 4 = OMACM.cmCoeff := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cmCoeff
  · have e : baseCoeff (-4) = OMACM8.cmTw := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cmTw
  · have e : baseCoeff 8 = OMACM8.cm2Tw := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cm2Tw
  · have e : baseCoeff (-8) = OMACM2.cm2Coeff := by norm_num [baseCoeff]
    rw [e]
    exact tw4REP_isBase_cm2Coeff

/-! #### The Jacobi symbol -/

/-- For `a ≡ 1 (mod 4)` and `b` even, `a ^ 2 + b ^ 2` is odd. -/
lemma tw4REP_odd {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) : (a ^ 2 + b ^ 2) % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  have h : (4 * k + 1) ^ 2 + (2 * j) ^ 2 = 2 * (8 * k ^ 2 + 4 * k + 2 * j ^ 2) + 1 := by ring
  rw [h]
  omega

/-- The Jacobi symbol of `n` takes the same value at two natural numbers that are congruent modulo
`4 * n.natAbs`, if one of them is odd. -/
lemma tw4REP_jacobiSym_congr (n : ℤ) {x y : ℕ} (hx : x % 2 = 1)
    (h : 4 * (n.natAbs : ℤ) ∣ (y : ℤ) - x) : jacobiSym n x = jacobiSym n y := by
  have hy : y % 2 = 1 := by
    obtain ⟨c, hc⟩ := h
    have hc' : (y : ℤ) - x = 2 * (2 * ((n.natAbs : ℤ) * c)) := by
      rw [hc]
      ring
    omega
  have hmod : x % (4 * n.natAbs) = y % (4 * n.natAbs) :=
    Nat.modEq_iff_dvd.mpr (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h)
  rw [jacobiSym.mod_right n (Nat.odd_iff.mpr hx), jacobiSym.mod_right n (Nat.odd_iff.mpr hy), hmod]

/-- The same statement for two nonnegative integers. -/
lemma tw4REP_jacobiSym_toNat_congr (n : ℤ) {x y : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x % 2 = 1) (h : 4 * (n.natAbs : ℤ) ∣ y - x) :
    jacobiSym n x.toNat = jacobiSym n y.toNat := by
  lift x to ℕ using hx0
  lift y to ℕ using hy0
  rw [Int.toNat_natCast, Int.toNat_natCast]
  exact tw4REP_jacobiSym_congr n (by omega) h

/-! #### The periodic weights -/

/-- The weight attached to a function `w` of the second variable: at the pairs `(a, b)` with
`a ≡ 1 (mod 4)` and `b` even it is `w b` times the Jacobi symbol of `n` at `a ^ 2 + b ^ 2`, and it
vanishes at the other pairs. -/
def tw4REP_phi (n : ℤ) (w : ℤ → ℤ) (a b : ℤ) : ℤ :=
  if a % 4 = 1 ∧ b % 2 = 0 then w b * jacobiSym n (a ^ 2 + b ^ 2).toNat else 0

/-- If `w` only depends on its argument modulo `8`, the weight `tw4REP_phi n w` is periodic of
period `8 * n.natAbs` in each variable. -/
lemma tw4REP_isPeriodic2 (n : ℤ) (w : ℤ → ℤ) (hw : ∀ b k : ℤ, w (b + 8 * k) = w b) :
    IsPeriodic2 (8 * n.natAbs) (tw4REP_phi n w) := by
  intro a b
  have hM : ((8 * n.natAbs : ℕ) : ℤ) = 8 * (n.natAbs : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hM]
  constructor
  · unfold tw4REP_phi
    by_cases h : a % 4 = 1 ∧ b % 2 = 0
    · have h' : (a + 8 * (n.natAbs : ℤ)) % 4 = 1 ∧ b % 2 = 0 := ⟨by omega, h.2⟩
      rw [if_pos h, if_pos h']
      congr 1
      symm
      exact tw4REP_jacobiSym_toNat_congr n (by positivity) (by positivity) (tw4REP_odd h.1 h.2)
        ⟨2 * (2 * a + 8 * (n.natAbs : ℤ)), by ring⟩
    · have h' : ¬ ((a + 8 * (n.natAbs : ℤ)) % 4 = 1 ∧ b % 2 = 0) :=
        fun h'' ↦ h ⟨by omega, h''.2⟩
      rw [if_neg h, if_neg h']
  · unfold tw4REP_phi
    by_cases h : a % 4 = 1 ∧ b % 2 = 0
    · have h' : a % 4 = 1 ∧ (b + 8 * (n.natAbs : ℤ)) % 2 = 0 := ⟨h.1, by omega⟩
      rw [if_pos h, if_pos h', hw]
      congr 1
      symm
      exact tw4REP_jacobiSym_toNat_congr n (by positivity) (by positivity) (tw4REP_odd h.1 h.2)
        ⟨2 * (2 * b + 8 * (n.natAbs : ℤ)), by ring⟩
    · have h' : ¬ (a % 4 = 1 ∧ (b + 8 * (n.natAbs : ℤ)) % 2 = 0) :=
        fun h'' ↦ h ⟨h''.1, by omega⟩
      rw [if_neg h, if_neg h']

/-! #### The lattice sum -/

/-- The product of the Jacobi symbol `jacobiSym n m` and of a sum over the pairs `(a, b)` with
`a ^ 2 + b ^ 2 = m`, `a ≡ 1 (mod 4)` and `b` even is the sum over the whole circle
`a ^ 2 + b ^ 2 = m` attached to the weights `tw4REP_phi n wa` and `tw4REP_phi n wb`. -/
lemma tw4REP_latticeCoeff (n : ℤ) (wa wb : ℤ → ℤ) (m : ℕ) :
    jacobiSym n m * tw4REP_sum wa wb m =
      latticeCoeff (tw4REP_phi n wa) (tw4REP_phi n wb) m := by
  unfold tw4REP_sum latticeCoeff
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold tw4REP_phi
  by_cases h1 : v.1 ^ 2 + v.2 ^ 2 = m
  · by_cases h2 : v.1 % 4 = 1 ∧ v.2 % 2 = 0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, if_pos h2, h1, Int.toNat_natCast]
      ring
    · rw [if_neg (fun h ↦ h2 h.2), if_pos h1, if_neg h2, if_neg h2]
      ring
  · rw [if_neg (fun h ↦ h1 h.1), if_neg h1]

/-- The twist by the Jacobi symbol of `n ≠ 0` of a sequence of the type `tw4REP_IsBase` is a
lattice sum with weights that are periodic of period `8 * n.natAbs`. -/
lemma tw4REP_exists_of_isBase {c : ℕ → ℤ} (hc : tw4REP_IsBase c) (n : ℤ) (hn : n ≠ 0) :
    ∃ (M : ℕ) (φa φb : ℤ → ℤ → ℤ), 0 < M ∧ IsPeriodic2 M φa ∧ IsPeriodic2 M φb ∧
      ∀ m : ℕ, jacobiSym n m * c m = latticeCoeff φa φb m := by
  obtain ⟨wa, wb, hwa, hwb, h⟩ := hc
  refine ⟨8 * n.natAbs, tw4REP_phi n wa, tw4REP_phi n wb, ?_, tw4REP_isPeriodic2 n wa hwa,
    tw4REP_isPeriodic2 n wb hwb, fun m ↦ ?_⟩
  · have h0 : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    omega
  · rw [h m]
    exact tw4REP_latticeCoeff n wa wb m

theorem twCoeff_eq_latticeCoeff (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ))
    (n : ℤ) (hn : n ≠ 0) :
    ∃ (M : ℕ) (φa φb : ℤ → ℤ → ℤ), 0 < M ∧ IsPeriodic2 M φa ∧ IsPeriodic2 M φb ∧
      ∀ m : ℕ, twCoeff D n m = latticeCoeff φa φb m := by
  exact tw4REP_exists_of_isBase (tw4REP_isBase_baseCoeff D hD) n hn

end OMATW

end tw4REP_piece

section tw4TG1_piece

namespace OMATW



-- Work package TG1: the theta series of a lattice sum with periodic weights.
--
-- Let φa and φb be periodic of period M in each variable and let c(m) = latticeCoeff φa φb m.
--   * The weights are bounded and the circle a ^ 2 + b ^ 2 = m has at most 2 (2 sqrt m + 1)
--     integer points, all with |a|, |b| ≤ sqrt m: this gives |c(m)| ≤ K m (latticeCoeff_bound).
--   * For t > 0 the series g(t) = sum over m of c(m) exp (-π m t) is the double series over the
--     pairs (a, b) of (φa a b * a + φb a b * b) exp (-π (a ^ 2 + b ^ 2) t). Splitting according
--     to the residues (r, s) of (a, b) modulo M, it is the finite sum over 0 ≤ r, s < M of
--       φa r s * A_r(t) * B_s(t) + φb r s * B_r(t) * A_s(t),
--     where, with the kernels of the Hurwitz zeta files of Mathlib,
--       A_r(t) = sum over a ≡ r (M) of a exp (-π a ^ 2 t) = M * oddKernel (r / M) (M ^ 2 t),
--       B_s(t) = sum over b ≡ s (M) of exp (-π b ^ 2 t) = evenKernel (s / M) (M ^ 2 t).
--   * The functional equations oddKernel a x = x ^ (-3/2) * sinKernel a (1 / x) and
--     evenKernel a x = x ^ (-1/2) * cosKernel a (1 / x), the exponential decay of sinKernel and
--     the boundedness of cosKernel at infinity give A_r(t) = O(t ^ k) for every k and
--     B_s(t) = O(t ^ (-1/2)) as t → 0+, whence g(t) = O(t ^ N) for every N
--     (latticeTheta_isBigO_zero).
--
-- Main results: latticeCoeff_bound, latticeTheta_isBigO_zero.
-- The names of all auxiliary declarations start with tw4TG1_.

-- Part 1: periodic weights are bounded.

/-- A weight that is periodic in the first variable is invariant under the translations of the
first variable by the multiples of the period. -/
lemma tw4TG1_periodic_fst {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b k : ℤ) :
    w (a + k * M) b = w a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← (h (a + (i : ℤ) * M) b).1]
    congr 1
    ring
  | pred i ih =>
    rw [← ih, ← (h (a + (-(i : ℤ) - 1) * M) b).1]
    congr 1
    ring

/-- A weight that is periodic in the second variable is invariant under the translations of the
second variable by the multiples of the period. -/
lemma tw4TG1_periodic_snd {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b k : ℤ) :
    w a (b + k * M) = w a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← (h a (b + (i : ℤ) * M)).2]
    congr 1
    ring
  | pred i ih =>
    rw [← ih, ← (h a (b + (-(i : ℤ) - 1) * M)).2]
    congr 1
    ring

/-- A periodic weight only depends on the residues of its arguments modulo the period. -/
lemma tw4TG1_periodic_emod {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b : ℤ) :
    w (a % (M : ℤ)) (b % (M : ℤ)) = w a b := by
  have e1 : a % (M : ℤ) = a + (-(a / (M : ℤ))) * M := by
    have := Int.emod_add_mul_ediv a (M : ℤ)
    linarith
  have e2 : b % (M : ℤ) = b + (-(b / (M : ℤ))) * M := by
    have := Int.emod_add_mul_ediv b (M : ℤ)
    linarith
  rw [e1, e2, tw4TG1_periodic_fst h, tw4TG1_periodic_snd h]

/-- The residue modulo a positive integer `M` lies in the interval `[0, M)`. -/
lemma tw4TG1_emod_mem {M : ℕ} (hM : 0 < M) (a : ℤ) : a % (M : ℤ) ∈ Finset.Ico (0 : ℤ) M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩

/-- A periodic weight is bounded. -/
lemma tw4TG1_exists_bound {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ a b : ℤ, |w a b| ≤ B := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, |w r s|, ?_, fun a b ↦ ?_⟩
  · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg _
  · rw [← tw4TG1_periodic_emod h a b]
    calc |w (a % (M : ℤ)) (b % (M : ℤ))|
        ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, |w (a % (M : ℤ)) s| :=
          Finset.single_le_sum (f := fun s ↦ |w (a % (M : ℤ)) s|) (fun s _ ↦ abs_nonneg _)
            (tw4TG1_emod_mem hM b)
      _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, |w r s| :=
          Finset.single_le_sum (f := fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) M, |w r s|)
            (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg _) (tw4TG1_emod_mem hM a)

-- Part 2: the integer points of the circle and the bound for the coefficients.

/-- The finite set of pairs over which `latticeCoeff φa φb m` sums. -/
noncomputable def tw4TG1_fiber (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m)

lemma tw4TG1_coeff_eq (φa φb : ℤ → ℤ → ℤ) (m : ℕ) :
    latticeCoeff φa φb m = ∑ v ∈ tw4TG1_fiber m, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2) := rfl

/-- The box condition in the definition of the fiber is automatic. -/
lemma tw4TG1_mem_fiber {m : ℕ} {v : ℤ × ℤ} : v ∈ tw4TG1_fiber m ↔ v.1 ^ 2 + v.2 ^ 2 = m := by
  unfold tw4TG1_fiber
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have h1 : v.1 ^ 2 ≤ m := by nlinarith [sq_nonneg v.2, h]
    have h2 : v.2 ^ 2 ≤ m := by nlinarith [sq_nonneg v.1, h]
    have h3 : v.1 ≤ v.1 ^ 2 := Int.le_self_sq v.1
    have h4 : -v.1 ≤ v.1 ^ 2 := by
      have := Int.le_self_sq (-v.1)
      rwa [neg_sq] at this
    have h5 : v.2 ≤ v.2 ^ 2 := Int.le_self_sq v.2
    have h6 : -v.2 ≤ v.2 ^ 2 := by
      have := Int.le_self_sq (-v.2)
      rwa [neg_sq] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- On the circle `a ^ 2 + b ^ 2 = m` the absolute value of a coordinate is at most `sqrt m`. -/
lemma tw4TG1_natAbs_le {m : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = m) : a.natAbs ≤ Nat.sqrt m := by
  rw [Nat.le_sqrt]
  have h4 : (a.natAbs : ℤ) * a.natAbs ≤ m := by
    rw [Int.natAbs_mul_self']
    nlinarith [sq_nonneg b]
  exact_mod_cast h4

/-- The circle `a ^ 2 + b ^ 2 = m` has at most `2 * (2 * sqrt m + 1)` integer points: the point
`(a, b)` is determined by `a` and the sign of `b`. -/
lemma tw4TG1_card_fiber_le (m : ℕ) : (tw4TG1_fiber m).card ≤ 2 * (2 * Nat.sqrt m + 1) := by
  have h := Finset.card_le_card_of_injOn (s := tw4TG1_fiber m)
    (t := Finset.Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m) ×ˢ Finset.range 2)
    (fun v : ℤ × ℤ ↦ (v.1, if 0 ≤ v.2 then 0 else 1))
    (fun v hv ↦ by
      rw [Finset.mem_coe, tw4TG1_mem_fiber] at hv
      have h1 := tw4TG1_natAbs_le hv
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      split_ifs <;> norm_num)
    (by
      intro v hv w hw hvw
      simp only [Finset.mem_coe, tw4TG1_mem_fiber] at hv hw
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨e1, h2⟩ := hvw
      have e2 : v.2 ^ 2 = w.2 ^ 2 := by
        rw [e1] at hv
        linarith
      have e3 : v.2 = w.2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with h | h
        · exact h
        · split_ifs at h2 <;> omega
      exact Prod.ext e1 e3)
  rw [Finset.card_product, Int.card_Icc, Finset.card_range] at h
  omega

theorem latticeCoeff_bound (M : ℕ) (hM : 0 < M) (φa φb : ℤ → ℤ → ℤ) (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) : ∃ K : ℝ, ∀ m : ℕ, |((latticeCoeff φa φb m : ℤ) : ℝ)| ≤ K * m := by
  obtain ⟨Ba, hBa0, hBa⟩ := tw4TG1_exists_bound hM ha
  obtain ⟨Bb, hBb0, hBb⟩ := tw4TG1_exists_bound hM hb
  refine ⟨((6 * (Ba + Bb) : ℤ) : ℝ), fun m ↦ ?_⟩
  have key : |latticeCoeff φa φb m| ≤ 6 * (Ba + Bb) * m := by
    rw [tw4TG1_coeff_eq]
    have h1 : |∑ v ∈ tw4TG1_fiber m, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)| ≤
        ∑ v ∈ tw4TG1_fiber m, |φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ v ∈ tw4TG1_fiber m, |φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2| ≤
        ∑ _v ∈ tw4TG1_fiber m, (Ba + Bb) * (Nat.sqrt m : ℤ) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [tw4TG1_mem_fiber] at hv
      have h3 : |v.1| ≤ (Nat.sqrt m : ℤ) := by
        have := tw4TG1_natAbs_le hv
        rw [Int.abs_eq_natAbs]
        exact_mod_cast this
      have h4 : |v.2| ≤ (Nat.sqrt m : ℤ) := by
        have := tw4TG1_natAbs_le (a := v.2) (b := v.1) (m := m) (by linarith)
        rw [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc |φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2|
          ≤ |φa v.1 v.2 * v.1| + |φb v.1 v.2 * v.2| := abs_add_le _ _
        _ = |φa v.1 v.2| * |v.1| + |φb v.1 v.2| * |v.2| := by rw [abs_mul, abs_mul]
        _ ≤ Ba * (Nat.sqrt m : ℤ) + Bb * (Nat.sqrt m : ℤ) :=
          add_le_add (mul_le_mul (hBa _ _) h3 (abs_nonneg _) hBa0)
            (mul_le_mul (hBb _ _) h4 (abs_nonneg _) hBb0)
        _ = (Ba + Bb) * (Nat.sqrt m : ℤ) := by ring
    have h5 : ∑ _v ∈ tw4TG1_fiber m, (Ba + Bb) * (Nat.sqrt m : ℤ) =
        (Ba + Bb) * (((tw4TG1_fiber m).card : ℤ) * (Nat.sqrt m : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have h6 : ((tw4TG1_fiber m).card : ℤ) * (Nat.sqrt m : ℤ) ≤ 6 * m := by
      have h7 := tw4TG1_card_fiber_le m
      have h8 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      have h9 : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
      have h10 : (tw4TG1_fiber m).card * Nat.sqrt m ≤ 6 * m := by
        calc (tw4TG1_fiber m).card * Nat.sqrt m
            ≤ (2 * (2 * Nat.sqrt m + 1)) * Nat.sqrt m := Nat.mul_le_mul_right _ h7
          _ = 4 * (Nat.sqrt m * Nat.sqrt m) + 2 * Nat.sqrt m := by ring
          _ ≤ 6 * m := by omega
      exact_mod_cast h10
    have hB : 0 ≤ Ba + Bb := by linarith
    have h11 := mul_le_mul_of_nonneg_left h6 hB
    linarith
  have h := (Int.cast_le (R := ℝ)).mpr key
  rw [Int.cast_abs] at h
  push_cast at h ⊢
  linarith

-- Part 3: the one-variable theta series along a residue class, in terms of the kernels of the
-- Hurwitz zeta functions.

/-- The terms of the series `A_r(t)`, the sum of `a * exp (-π a ^ 2 t)` over the integers
`a ≡ r (mod M)`, extended by zero to all integers. -/
noncomputable def tw4TG1_termA (M : ℕ) (r : ℤ) (t : ℝ) (a : ℤ) : ℝ :=
  if a % (M : ℤ) = r then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * t) else 0

/-- The terms of the series `B_s(t)`, the sum of `exp (-π b ^ 2 t)` over the integers
`b ≡ s (mod M)`, extended by zero to all integers. -/
noncomputable def tw4TG1_termB (M : ℕ) (s : ℤ) (t : ℝ) (b : ℤ) : ℝ :=
  if b % (M : ℤ) = s then Real.exp (-Real.pi * (b : ℝ) ^ 2 * t) else 0

/-- The sum `A_r(t)` of the first series. -/
noncomputable def tw4TG1_kerA (M : ℕ) (r : ℤ) (t : ℝ) : ℝ :=
  (M : ℝ) * HurwitzZeta.oddKernel (((r : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)

/-- The sum `B_s(t)` of the second series. -/
noncomputable def tw4TG1_kerB (M : ℕ) (s : ℤ) (t : ℝ) : ℝ :=
  HurwitzZeta.evenKernel (((s : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)

/-- The map `n ↦ M * n + r` is injective. -/
lemma tw4TG1_injective {M : ℕ} (hM : 0 < M) (r : ℤ) :
    Function.Injective (fun n : ℤ ↦ (M : ℤ) * n + r) := by
  intro a b hab
  simp only at hab
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  exact mul_left_cancel₀ hMz (by linarith)

/-- An integer that is not of the form `M * n + r` is not congruent to `r` modulo `M`. -/
lemma tw4TG1_not_emod {M : ℕ} {r a : ℤ} (ha : a ∉ Set.range (fun n : ℤ ↦ (M : ℤ) * n + r)) :
    ¬ a % (M : ℤ) = r := by
  intro h4
  apply ha
  refine ⟨a / (M : ℤ), ?_⟩
  simp only
  rw [← h4]
  exact Int.mul_ediv_add_emod a M

/-- The residue of `M * n + r` modulo `M` is `r`, for `0 ≤ r < M`. -/
lemma tw4TG1_emod_eq {M : ℕ} {r : ℤ} (hr0 : 0 ≤ r) (hrM : r < M) (n : ℤ) :
    ((M : ℤ) * n + r) % (M : ℤ) = r := by
  rw [Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt hr0 hrM

/-- The first series in terms of the odd kernel. -/
lemma tw4TG1_hasSum_termA {M : ℕ} (hM : 0 < M) {r : ℤ} (hr0 : 0 ≤ r) (hrM : r < M) {t : ℝ}
    (ht : 0 < t) : HasSum (tw4TG1_termA M r t) (tw4TG1_kerA M r t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := (HurwitzZeta.hasSum_int_oddKernel ((r : ℝ) / (M : ℝ)) (x := (M : ℝ) ^ 2 * t)
    (by positivity)).mul_left (M : ℝ)
  unfold tw4TG1_kerA
  refine ((tw4TG1_injective hM r).hasSum_iff (f := tw4TG1_termA M r t) ?_).mp
    (h.congr_fun fun n ↦ ?_)
  · intro a ha
    simp only [tw4TG1_termA, if_neg (tw4TG1_not_emod ha)]
  · simp only [Function.comp, tw4TG1_termA]
    rw [if_pos (tw4TG1_emod_eq hr0 hrM n)]
    push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (r : ℝ) / M) = M * n + r := by field_simp
    have e2 : -Real.pi * ((n : ℝ) + (r : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) =
        -Real.pi * ((M : ℝ) * n + r) ^ 2 * t := by
      rw [← e1]
      ring
    rw [e2, ← mul_assoc, e1]

/-- The second series in terms of the even kernel. -/
lemma tw4TG1_hasSum_termB {M : ℕ} (hM : 0 < M) {s : ℤ} (hs0 : 0 ≤ s) (hsM : s < M) {t : ℝ}
    (ht : 0 < t) : HasSum (tw4TG1_termB M s t) (tw4TG1_kerB M s t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := HurwitzZeta.hasSum_int_evenKernel ((s : ℝ) / (M : ℝ)) (t := (M : ℝ) ^ 2 * t)
    (by positivity)
  unfold tw4TG1_kerB
  refine ((tw4TG1_injective hM s).hasSum_iff (f := tw4TG1_termB M s t) ?_).mp
    (h.congr_fun fun n ↦ ?_)
  · intro b hb
    simp only [tw4TG1_termB, if_neg (tw4TG1_not_emod hb)]
  · simp only [Function.comp, tw4TG1_termB]
    rw [if_pos (tw4TG1_emod_eq hs0 hsM n)]
    push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (s : ℝ) / M) = M * n + s := by field_simp
    have e2 : -Real.pi * ((n : ℝ) + (s : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) =
        -Real.pi * ((M : ℝ) * n + s) ^ 2 * t := by
      rw [← e1]
      ring
    rw [e2]

-- Part 4: the theta series as a finite sum of products of one-variable theta series.

/-- The term of the pair `(a, b)` in the theta series. -/
noncomputable def tw4TG1_W (φa φb : ℤ → ℤ → ℤ) (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  ((φa x.1 x.2 * x.1 + φb x.1 x.2 * x.2 : ℤ) : ℝ) *
    Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)

/-- The sum of the theta series: a finite sum of products of kernels. -/
noncomputable def tw4TG1_G (M : ℕ) (φa φb : ℤ → ℤ → ℤ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
    ((φa r s : ℝ) * (tw4TG1_kerA M r t * tw4TG1_kerB M s t) +
      (φb r s : ℝ) * (tw4TG1_kerB M r t * tw4TG1_kerA M s t))

/-- The term of the pair `(a, b)`, split according to the residues modulo `M`: only the residues
of `a` and `b` contribute. -/
lemma tw4TG1_W_eq {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) (t : ℝ) (x : ℤ × ℤ) :
    tw4TG1_W φa φb t x = ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
      ((φa r s : ℝ) * (tw4TG1_termA M r t x.1 * tw4TG1_termB M s t x.2) +
        (φb r s : ℝ) * (tw4TG1_termB M r t x.1 * tw4TG1_termA M s t x.2)) := by
  rw [Finset.sum_eq_single_of_mem _ (tw4TG1_emod_mem hM x.1),
    Finset.sum_eq_single_of_mem _ (tw4TG1_emod_mem hM x.2)]
  · simp only [tw4TG1_termA, tw4TG1_termB, if_true]
    rw [tw4TG1_periodic_emod ha, tw4TG1_periodic_emod hb, tw4TG1_W]
    have e : -Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t =
        -Real.pi * (x.1 : ℝ) ^ 2 * t + -Real.pi * (x.2 : ℝ) ^ 2 * t := by ring
    rw [e, Real.exp_add]
    push_cast
    ring
  · intro s _ hs'
    have h : ¬ x.2 % (M : ℤ) = s := fun h ↦ hs' h.symm
    simp only [tw4TG1_termA, tw4TG1_termB, if_neg h, mul_zero, add_zero]
  · intro r _ hr'
    have h : ¬ x.1 % (M : ℤ) = r := fun h ↦ hr' h.symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp only [tw4TG1_termA, tw4TG1_termB, if_neg h, zero_mul, mul_zero, add_zero]

/-- The double series over the pairs `(a, b)`. -/
lemma tw4TG1_hasSum_W {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) {t : ℝ} (ht : 0 < t) :
    HasSum (tw4TG1_W φa φb t) (tw4TG1_G M φa φb t) := by
  have h : HasSum (fun x : ℤ × ℤ ↦ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
      ((φa r s : ℝ) * (tw4TG1_termA M r t x.1 * tw4TG1_termB M s t x.2) +
        (φb r s : ℝ) * (tw4TG1_termB M r t x.1 * tw4TG1_termA M s t x.2)))
      (tw4TG1_G M φa φb t) := by
    unfold tw4TG1_G
    refine hasSum_sum fun r hr ↦ hasSum_sum fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hr hs
    have hAr := tw4TG1_hasSum_termA hM hr.1 hr.2 ht
    have hBr := tw4TG1_hasSum_termB hM hr.1 hr.2 ht
    have hAs := tw4TG1_hasSum_termA hM hs.1 hs.2 ht
    have hBs := tw4TG1_hasSum_termB hM hs.1 hs.2 ht
    exact ((hAr.mul hBs (summable_mul_of_summable_norm hAr.summable.norm
      hBs.summable.norm)).mul_left _).add
        ((hBr.mul hAs (summable_mul_of_summable_norm hBr.summable.norm
          hAs.summable.norm)).mul_left _)
  exact h.congr_fun fun x ↦ tw4TG1_W_eq hM ha hb t x

/-- The theta series of the lattice sum: the double series regrouped along `a ^ 2 + b ^ 2`. -/
lemma tw4TG1_hasSum_theta {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((latticeCoeff φa φb m : ℤ) : ℝ) * Real.exp (-Real.pi * m * t))
      (tw4TG1_G M φa φb t) := by
  have h := (tw4TG1_hasSum_W hM ha hb ht).tsum_fiberwise
    (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}) (tw4TG1_W φa φb t)]
  rw [tsum_eq_sum (s := tw4TG1_fiber n)]
  · rw [tw4TG1_coeff_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [tw4TG1_mem_fiber] at hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv
      rw [tw4TG1_W, h2]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv]
      exact Int.toNat_natCast n
  · intro v hv
    rw [tw4TG1_mem_fiber] at hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · exfalso
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have h0 : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
      apply hv
      omega
    · rw [Set.indicator_of_notMem hmem]

-- Part 5: the behaviour of the kernels at 0, from their functional equations and their
-- behaviour at infinity.

/-- As `t → 0+`, `1 / (c * t) → +∞`. -/
lemma tw4TG1_tendsto_inv {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ 1 / (c * t)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have h2 : Filter.Tendsto (fun t : ℝ ↦ c⁻¹ * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    h1.const_mul_atTop (inv_pos.mpr hc)
  refine h2.congr fun t ↦ ?_
  rw [one_div, mul_inv]

/-- The odd kernel decays faster than any power at 0. -/
lemma tw4TG1_odd_isBigO (a : UnitAddCircle) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    (fun t : ℝ ↦ HurwitzZeta.oddKernel a (c * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ k := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  have h1 : HurwitzZeta.sinKernel a =O[Filter.atTop] fun x : ℝ ↦ x ^ (-(k + 3 / 2)) :=
    hO.trans (isLittleO_exp_neg_mul_rpow_atTop hp _).isBigO
  have h2 := h1.comp_tendsto (tw4TG1_tendsto_inv hc)
  have h3 : (fun t : ℝ ↦ 1 / (c * t) ^ (3 / 2 : ℝ) * HurwitzZeta.sinKernel a (1 / (c * t)))
      =O[nhdsWithin 0 (Set.Ioi 0)]
      fun t : ℝ ↦ 1 / (c * t) ^ (3 / 2 : ℝ) * (1 / (c * t)) ^ (-(k + 3 / 2)) :=
    (Asymptotics.isBigO_refl _ _).mul h2
  have h4 : (fun t : ℝ ↦ 1 / (c * t) ^ (3 / 2 : ℝ) * (1 / (c * t)) ^ (-(k + 3 / 2)))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ c ^ k * t ^ k := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hct : 0 < c * t := mul_pos hc ht'
    rw [one_div, one_div, Real.inv_rpow hct.le, ← Real.rpow_neg hct.le, ← Real.rpow_neg hct.le,
      ← Real.rpow_add hct, ← Real.mul_rpow hc.le ht'.le]
    congr 1
    ring
  have h5 : (fun t : ℝ ↦ HurwitzZeta.oddKernel a (c * t)) =
      fun t : ℝ ↦ 1 / (c * t) ^ (3 / 2 : ℝ) * HurwitzZeta.sinKernel a (1 / (c * t)) := by
    funext t
    exact HurwitzZeta.oddKernel_functional_equation a (c * t)
  rw [h5]
  exact (h3.trans_eventuallyEq h4).trans (Asymptotics.isBigO_const_mul_self (c ^ k) _ _)

/-- The even kernel is `O(t ^ (-1/2))` at 0. -/
lemma tw4TG1_even_isBigO (a : UnitAddCircle) {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ HurwitzZeta.evenKernel a (c * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  have h0 : (fun x : ℝ ↦ Real.exp (-p * x)) =O[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have h := (isLittleO_exp_neg_mul_rpow_atTop hp 0).isBigO
    simpa using h
  have h1 : HurwitzZeta.cosKernel a =O[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have h := (hO.trans h0).add (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) Filter.atTop)
    simpa using h
  have h2 := h1.comp_tendsto (tw4TG1_tendsto_inv hc)
  have h3 : (fun t : ℝ ↦ 1 / (c * t) ^ (1 / 2 : ℝ) * HurwitzZeta.cosKernel a (1 / (c * t)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ 1 / (c * t) ^ (1 / 2 : ℝ) * 1 :=
    (Asymptotics.isBigO_refl _ _).mul h2
  have h4 : (fun t : ℝ ↦ 1 / (c * t) ^ (1 / 2 : ℝ) * 1)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ c ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hct : 0 < c * t := mul_pos hc ht'
    rw [mul_one, one_div, ← Real.rpow_neg hct.le, ← Real.mul_rpow hc.le ht'.le]
  have h5 : (fun t : ℝ ↦ HurwitzZeta.evenKernel a (c * t)) =
      fun t : ℝ ↦ 1 / (c * t) ^ (1 / 2 : ℝ) * HurwitzZeta.cosKernel a (1 / (c * t)) := by
    funext t
    exact HurwitzZeta.evenKernel_functional_equation a (c * t)
  rw [h5]
  exact (h3.trans_eventuallyEq h4).trans
    (Asymptotics.isBigO_const_mul_self (c ^ (-(1 / 2) : ℝ)) _ _)

/-- The product of an odd kernel and an even kernel decays faster than any power at 0. -/
lemma tw4TG1_prod_isBigO (a b : UnitAddCircle) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    (fun t : ℝ ↦ HurwitzZeta.oddKernel a (c * t) * HurwitzZeta.evenKernel b (c * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ) := by
  have h := (tw4TG1_odd_isBigO a hc ((N : ℝ) + 1 / 2)).mul (tw4TG1_even_isBigO b hc)
  refine h.trans_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [← Real.rpow_add ht']
  congr 1
  ring

/-- The sum of the theta series decays faster than any power at 0. -/
lemma tw4TG1_G_isBigO (M : ℕ) (hM : 0 < M) (φa φb : ℤ → ℤ → ℤ) (N : ℕ) :
    (fun t : ℝ ↦ tw4TG1_G M φa φb t)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ) := by
  have hc : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  unfold tw4TG1_G
  refine Asymptotics.IsBigO.fun_sum fun r _ ↦ Asymptotics.IsBigO.fun_sum fun s _ ↦ ?_
  have h1 := (tw4TG1_prod_isBigO (((r : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
    (((s : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) hc N).const_mul_left ((φa r s : ℝ) * (M : ℝ))
  have h2 := (tw4TG1_prod_isBigO (((s : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)
    (((r : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) hc N).const_mul_left ((φb r s : ℝ) * (M : ℝ))
  refine (h1.add h2).congr_left fun t ↦ ?_
  unfold tw4TG1_kerA tw4TG1_kerB
  ring

theorem latticeTheta_isBigO_zero (M : ℕ) (hM : 0 < M) (φa φb : ℤ → ℤ → ℤ) (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) (N : ℕ) :
    (fun t : ℝ ↦ ∑' m : ℕ, ((latticeCoeff φa φb m : ℤ) : ℝ) * Real.exp (-Real.pi * m * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ) := by
  refine (tw4TG1_G_isBigO M hM φa φb N).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (tw4TG1_hasSum_theta hM ha hb ht).tsum_eq.symm

end OMATW

end tw4TG1_piece

section tw4TG3_piece

namespace OMATW



/-! ### TG3: absolute convergence of the Dirichlet series of a lattice sum on Re s > 3/2 -/

/-! Write `r = s.re`. A weight that is periodic of period `M > 0` in each variable only takes the
  values it takes on the square `[0, M) × [0, M)`, so there is an integer `B` with `|φa a b| ≤ B`
  and `|φb a b| ≤ B` for all `a`, `b`. The weight `φa a b * a + φb a b * b` of the point `(a, b)`
  therefore has absolute value at most `2 * B * max |a| |b|`. The norm of the `n`-th term of the
  Dirichlet series is `|latticeCoeff φa φb n| / n ^ r`, which is at most the sum of
  `|φa a b * a + φb a b * b| / n ^ r` over the pairs `(a, b)` with `a ^ 2 + b ^ 2 = n`, and each
  summand is at most `2 * B * (max |a| |b|) ^ (-(2 * r - 1))`. The lattice sum of
  `(max |a| |b|) ^ (-k)` over all pairs of integers converges for `2 < k`, and the fibers of
  `(a, b) ↦ a ^ 2 + b ^ 2` are pairwise disjoint, so the sums over the fibers form a summable
  family indexed by `n` (`OMACM.cmH_summable_fiber_sums`). -/

/-- A weight that is periodic of period `M` in each variable only depends on the residues of its
  arguments modulo `M`. -/
lemma tw4TG3_periodic_emod {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b : ℤ) :
    w (a % M) (b % M) = w a b := by
  unfold IsPeriodic2 at h
  have h1 : ∀ b : ℤ, Function.Periodic (fun a : ℤ ↦ w a b) (M : ℤ) := fun b a ↦ (h a b).1
  have h2 : ∀ a : ℤ, Function.Periodic (fun b : ℤ ↦ w a b) (M : ℤ) := fun a b ↦ (h a b).2
  rw [Int.emod_def, Int.emod_def, mul_comm (M : ℤ) (a / M), mul_comm (M : ℤ) (b / M)]
  exact ((h1 _).sub_int_mul_eq (a / M)).trans ((h2 a).sub_int_mul_eq (b / M))

/-- A weight that is periodic of period `M > 0` in each variable is bounded: the sum of the
  absolute values of its values on the square `[0, M) × [0, M)` is a bound. -/
lemma tw4TG3_exists_bound {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) :
    ∃ B : ℤ, ∀ a b : ℤ, |w a b| ≤ B := by
  refine ⟨∑ v ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, |w v.1 v.2|, fun a b ↦ ?_⟩
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hmem : (a % M, b % M) ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M := by
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg a hM'.ne', Int.emod_lt_of_pos a hM'⟩,
      ⟨Int.emod_nonneg b hM'.ne', Int.emod_lt_of_pos b hM'⟩⟩
  rw [← tw4TG3_periodic_emod h a b]
  exact Finset.single_le_sum (f := fun v : ℤ × ℤ ↦ |w v.1 v.2|) (fun v _ ↦ abs_nonneg _) hmem

/-- The absolute value of the weight of a pair is at most `2 * B` times the sup norm of the
  pair, where `B` bounds the two weight functions. -/
lemma tw4TG3_abs_weight_le {φa φb : ℤ → ℤ → ℤ} {B : ℤ} (hBa : ∀ a b : ℤ, |φa a b| ≤ B)
    (hBb : ∀ a b : ℤ, |φb a b| ≤ B) (a b : ℤ) :
    ((|φa a b * a + φb a b * b| : ℤ) : ℝ) ≤ 2 * (B : ℝ) * ‖![a, b]‖ := by
  have hB0 : (0 : ℤ) ≤ B := (abs_nonneg _).trans (hBa 0 0)
  have h1 : |φa a b * a + φb a b * b| ≤ B * |a| + B * |b| :=
    calc |φa a b * a + φb a b * b| ≤ |φa a b * a| + |φb a b * b| := abs_add_le _ _
      _ = |φa a b| * |a| + |φb a b| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ B * |a| + B * |b| :=
        add_le_add (mul_le_mul_of_nonneg_right (hBa a b) (abs_nonneg a))
          (mul_le_mul_of_nonneg_right (hBb a b) (abs_nonneg b))
  have h2 : ((|φa a b * a + φb a b * b| : ℤ) : ℝ) ≤
      (B : ℝ) * ((|a| : ℤ) : ℝ) + (B : ℝ) * ((|b| : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ((|a| : ℤ) : ℝ) ≤ ‖![a, b]‖ := EisensteinSeries.abs_le_left_of_norm b a
  have h4 : ((|b| : ℤ) : ℝ) ≤ ‖![a, b]‖ := EisensteinSeries.abs_le_right_of_norm b a
  have hB0' : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB0
  calc ((|φa a b * a + φb a b * b| : ℤ) : ℝ)
      ≤ (B : ℝ) * ((|a| : ℤ) : ℝ) + (B : ℝ) * ((|b| : ℤ) : ℝ) := h2
    _ ≤ (B : ℝ) * ‖![a, b]‖ + (B : ℝ) * ‖![a, b]‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h3 hB0') (mul_le_mul_of_nonneg_left h4 hB0')
    _ = 2 * (B : ℝ) * ‖![a, b]‖ := by ring

/-- If `a ^ 2 + b ^ 2 = n` then the sup norm of `(a, b)` divided by `n ^ r` is at most the sup
  norm to the power `-(2 * r - 1)`. -/
lemma tw4TG3_norm_div_le {r : ℝ} (hr : 0 ≤ r) {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    ‖![a, b]‖ / (n : ℝ) ^ r ≤ ‖![a, b]‖ ^ (-(2 * r - 1)) := by
  have hM0 : 0 ≤ ‖![a, b]‖ := norm_nonneg _
  have hM2 : ‖![a, b]‖ ^ 2 ≤ (n : ℝ) := by
    have h2 := OMACM.cmH_norm_sq_le a b
    rw [h] at h2
    exact_mod_cast h2
  rcases hM0.eq_or_lt with hM | hM
  · -- the sup norm vanishes, so the left-hand side is zero
    rw [← hM, zero_div]
    exact Real.rpow_nonneg le_rfl _
  · -- the sup norm `N` is positive: `N / n ^ r ≤ N / (N ^ 2) ^ r = N ^ (1 - 2 * r)`
    have hpow : ‖![a, b]‖ ^ (2 * r) ≤ (n : ℝ) ^ r := by
      rw [Real.rpow_mul hM0, Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) hM2 hr
    have hpos : 0 < ‖![a, b]‖ ^ (2 * r) := Real.rpow_pos_of_pos hM _
    have hEq : ‖![a, b]‖ ^ (-(2 * r - 1)) = ‖![a, b]‖ / ‖![a, b]‖ ^ (2 * r) := by
      rw [show -(2 * r - 1) = 1 - 2 * r by ring, Real.rpow_sub hM, Real.rpow_one]
    rw [hEq]
    exact div_le_div_of_nonneg_left hM0 hpos hpow

/-- The pointwise bound: if `a ^ 2 + b ^ 2 = n` then the absolute value of the weight of `(a, b)`
  divided by `n ^ r` is at most `2 * B` times the sup norm of `(a, b)` to the power
  `-(2 * r - 1)`. -/
lemma tw4TG3_abs_div_le {φa φb : ℤ → ℤ → ℤ} {B : ℤ} (hBa : ∀ a b : ℤ, |φa a b| ≤ B)
    (hBb : ∀ a b : ℤ, |φb a b| ≤ B) {r : ℝ} (hr : 0 ≤ r) {a b : ℤ} {n : ℕ}
    (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    ((|φa a b * a + φb a b * b| : ℤ) : ℝ) / (n : ℝ) ^ r ≤
      2 * (B : ℝ) * ‖![a, b]‖ ^ (-(2 * r - 1)) := by
  have hB0 : (0 : ℤ) ≤ B := (abs_nonneg _).trans (hBa 0 0)
  have hB0' : (0 : ℝ) ≤ 2 * (B : ℝ) := mul_nonneg zero_le_two (by exact_mod_cast hB0)
  calc ((|φa a b * a + φb a b * b| : ℤ) : ℝ) / (n : ℝ) ^ r
      ≤ (2 * (B : ℝ) * ‖![a, b]‖) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right (tw4TG3_abs_weight_le hBa hBb a b)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = 2 * (B : ℝ) * (‖![a, b]‖ / (n : ℝ) ^ r) := mul_div_assoc _ _ _
    _ ≤ 2 * (B : ℝ) * ‖![a, b]‖ ^ (-(2 * r - 1)) :=
        mul_le_mul_of_nonneg_left (tw4TG3_norm_div_le hr h) hB0'

/-- The bound for a finite sum over pairs in the fiber of `(a, b) ↦ a ^ 2 + b ^ 2` over `n`. -/
lemma tw4TG3_abs_sum_div_le {φa φb : ℤ → ℤ → ℤ} {B : ℤ} (hBa : ∀ a b : ℤ, |φa a b| ≤ B)
    (hBb : ∀ a b : ℤ, |φb a b| ≤ B) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    ((|∑ v ∈ S, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)| : ℤ) : ℝ) / (n : ℝ) ^ r ≤
      2 * (B : ℝ) * ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * r - 1)) := by
  have h1 : ((|∑ v ∈ S, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)| : ℤ) : ℝ) ≤
      ∑ v ∈ S, ((|φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2| : ℤ) : ℝ) := by
    rw [← Int.cast_sum, Int.cast_le]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ((|∑ v ∈ S, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)| : ℤ) : ℝ) / (n : ℝ) ^ r
      ≤ (∑ v ∈ S, ((|φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2| : ℤ) : ℝ)) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = ∑ v ∈ S, ((|φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2| : ℤ) : ℝ) / (n : ℝ) ^ r :=
        Finset.sum_div _ _ _
    _ ≤ ∑ v ∈ S, 2 * (B : ℝ) * ‖![v.1, v.2]‖ ^ (-(2 * r - 1)) :=
        Finset.sum_le_sum (fun v hv ↦ tw4TG3_abs_div_le hBa hBb hr (hS v hv))
    _ = 2 * (B : ℝ) * ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * r - 1)) := (Finset.mul_sum _ _ _).symm

/-- The sum defining `latticeCoeff φa φb m` runs over a finite set of pairs `(a, b)` with
  `a ^ 2 + b ^ 2 = m`. -/
lemma tw4TG3_latticeCoeff_eq_sum (φa φb : ℤ → ℤ → ℤ) (m : ℕ) :
    ∃ S : Finset (ℤ × ℤ), (∀ v ∈ S, v.1 ^ 2 + v.2 ^ 2 = (m : ℤ)) ∧
      latticeCoeff φa φb m = ∑ v ∈ S, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2) := by
  unfold latticeCoeff
  refine ⟨_, ?_, rfl⟩
  intro v hv
  exact (Finset.mem_filter.mp hv).2

theorem lseriesSummable_latticeCoeff (M : ℕ) (hM : 0 < M) (φa φb : ℤ → ℤ → ℤ)
    (ha : IsPeriodic2 M φa) (hb : IsPeriodic2 M φb) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ ((latticeCoeff φa φb m : ℤ) : ℂ)) s := by
  -- a common bound `B = max Ba Bb` of the two weight functions
  obtain ⟨Ba, hBa⟩ := tw4TG3_exists_bound hM ha
  obtain ⟨Bb, hBb⟩ := tw4TG3_exists_bound hM hb
  have hBa' : ∀ a b : ℤ, |φa a b| ≤ max Ba Bb := fun a b ↦ (hBa a b).trans (le_max_left _ _)
  have hBb' : ∀ a b : ℤ, |φb a b| ≤ max Ba Bb := fun a b ↦ (hBb a b).trans (le_max_right _ _)
  have hB0 : (0 : ℤ) ≤ max Ba Bb := (abs_nonneg _).trans (hBa' 0 0)
  have hB0' : (0 : ℝ) ≤ 2 * ((max Ba Bb : ℤ) : ℝ) :=
    mul_nonneg zero_le_two (by exact_mod_cast hB0)
  have hr : 0 ≤ s.re := by linarith
  have hk : (2 : ℝ) < 2 * s.re - 1 := by linarith
  -- the index sets `S n` of the sums defining the coefficients
  choose S hS hSeq using tw4TG3_latticeCoeff_eq_sum φa φb
  -- comparison with `2 * B` times the sums of the sup norm to the power `-(2 * s.re - 1)`
  refine Summable.of_norm_bounded
    ((OMACM.cmH_summable_fiber_sums hk S hS).mul_left (2 * ((max Ba Bb : ℤ) : ℝ))) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact mul_nonneg hB0' (Finset.sum_nonneg (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  · rw [Complex.norm_intCast, ← Int.cast_abs, hSeq n]
    exact tw4TG3_abs_sum_div_le hBa' hBb' hr (S n) (hS n)

end OMATW

end tw4TG3_piece

section tw4TG2_piece

namespace OMATW

-- Package TG2: an entire continuation of a Dirichlet series from the rapid decay of its theta
-- series at `0`, with no functional equation. Write `g t = ∑ c m * exp (-π m t)` for `t > 0`.
-- The bound `|c m| ≤ K * m` makes `g` continuous on `(0, ∞)` and `O(exp (-(π / 2) t))` at
-- infinity; with the hypothesis that `g` is `O(t ^ N)` at `0` for every `N`, the Mellin transform
-- `Λ` of `g` converges for every `s` and is entire. It equals `π ^ (-s) Γ(s) * ∑ c m / m ^ s`
-- wherever the Dirichlet series converges absolutely (termwise integration), and
-- `L s = Λ s * π ^ s / Γ s`.
-- All names are fully qualified: no namespace is opened and nothing is defined.

/-- The bound `|c m| ≤ K * m` forces `c 0 = 0`. -/
lemma tw4TG2_c_zero {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m) : c 0 = 0 := by
  have h0 : |c 0| ≤ 0 := by
    have h := hbound 0
    rwa [Nat.cast_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

/-- A summable majorant for the terms of the theta series on `[a, ∞)`, `a > 0`. -/
lemma tw4TG2_summable_major (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a) * n)) := by
  have h : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  exact (Real.summable_pow_mul_exp_neg_nat_mul 1 h).mul_left K

/-- Termwise bound for `t ≥ a`. -/
lemma tw4TG2_norm_term_le {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    {a t : ℝ} (hat : a ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t)‖ ≤
      K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a) * n)) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-Real.pi * n * t) ≤ Real.exp (-(Real.pi * a) * n) := by
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le h0) (sub_nonneg.mpr hat)]
  calc |c n| * Real.exp (-Real.pi * n * t)
      ≤ (K * n) * Real.exp (-(Real.pi * a) * n) :=
        mul_le_mul (hbound n) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hbound n))
    _ = K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * a) * n)) := by ring

/-- The theta series converges for every `t > 0`. -/
lemma tw4TG2_summable_theta {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => c n * Real.exp (-Real.pi * n * t) :=
  Summable.of_norm_bounded (tw4TG2_summable_major K ht) (tw4TG2_norm_term_le hbound le_rfl)

/-- The theta series is continuous on the positive reals (Weierstrass test on `(x / 2, ∞)`). -/
lemma tw4TG2_continuousOn_theta {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t)) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hmem : Set.Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (half_lt_self hx0)
  have hc : ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-Real.pi * n * t))
      (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (tw4TG2_summable_major K (half_pos hx0)) ?_
    · fun_prop
    · intro n t ht
      exact tw4TG2_norm_term_le hbound (le_of_lt ht) n
  exact (hc.continuousAt hmem).continuousWithinAt

/-- Termwise bound for `t ≥ 1`, exhibiting the exponential decay in `t`: for `n ≥ 1` and
`t ≥ 1` one has `n / 2 + t / 2 ≤ n * t`, and the term with `n = 0` vanishes. -/
lemma tw4TG2_norm_term_le_exp {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-Real.pi * n * t)‖ ≤
      K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2)) * n)) *
        Real.exp (-(Real.pi / 2) * t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : ‖c 0 * Real.exp (-Real.pi * ((0 : ℕ) : ℝ) * t)‖ = 0 := by
      rw [tw4TG2_c_zero hbound, zero_mul, norm_zero]
    have hr : K * (((0 : ℕ) : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2)) * ((0 : ℕ) : ℝ))) *
        Real.exp (-(Real.pi / 2) * t) = 0 := by
      rw [Nat.cast_zero, pow_one, zero_mul, mul_zero, zero_mul]
    rw [hl, hr]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-Real.pi * n * t) ≤
        Real.exp (-(Real.pi * (1 / 2)) * n) * Real.exp (-(Real.pi / 2) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have key : (n : ℝ) / 2 + t / 2 ≤ n * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key Real.pi_pos.le]
    calc |c n| * Real.exp (-Real.pi * n * t)
        ≤ (K * n) *
            (Real.exp (-(Real.pi * (1 / 2)) * n) * Real.exp (-(Real.pi / 2) * t)) :=
          mul_le_mul (hbound n) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hbound n))
      _ = K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2)) * n)) *
            Real.exp (-(Real.pi / 2) * t) := by ring

/-- Exponential decay of the theta series at infinity. -/
lemma tw4TG2_theta_bound {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖∑' n : ℕ, c n * Real.exp (-Real.pi * n * t)‖ ≤ C * Real.exp (-(Real.pi / 2) * t) := by
  refine ⟨∑' n : ℕ, K * ((n : ℝ) ^ 1 * Real.exp (-(Real.pi * (1 / 2)) * n)), fun t ht => ?_⟩
  have hs := (tw4TG2_summable_major K (a := 1 / 2) one_half_pos).hasSum.mul_right
    (Real.exp (-(Real.pi / 2) * t))
  exact tsum_of_norm_bounded hs (tw4TG2_norm_term_le_exp hbound ht)

/-- The theta series is `O(exp (-(π / 2) t))` at infinity. -/
lemma tw4TG2_theta_isBigO_atTop {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ))
      (fun t : ℝ => Real.exp (-(Real.pi / 2) * t)) := by
  obtain ⟨C, hC⟩ := tw4TG2_theta_bound hbound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hC t ht

/-- The theta series is `O(t ^ (-b))` at `0` for every real `b`: this is the hypothesis of rapid
decay, used with a natural number `N ≥ -b`, since `t ^ N ≤ t ^ (-b)` for `0 < t < 1`. -/
lemma tw4TG2_theta_isBigO_zero {c : ℕ → ℝ}
    (hdecay : ∀ N : ℕ, (fun t : ℝ ↦ ∑' m : ℕ, c m * Real.exp (-Real.pi * m * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ)) (b : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ))
      (fun t : ℝ => t ^ (-b)) := by
  have h1 : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ => t ^ ((Nat.ceil (-b) : ℕ) : ℝ)) (fun t : ℝ => t ^ (-b)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (Nat.le_ceil _)
  exact Complex.isBigO_ofReal_left.mpr ((hdecay (Nat.ceil (-b))).trans h1)

/-- The Mellin transform of the theta series converges for every `s`. -/
lemma tw4TG2_mellinConvergent_theta {c : ℕ → ℝ} {K : ℝ}
    (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    (hdecay : ∀ N : ℕ, (fun t : ℝ ↦ ∑' m : ℕ, c m * Real.exp (-Real.pi * m * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ)) (s : ℂ) :
    MellinConvergent
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) s :=
  mellinConvergent_of_isBigO_rpow_exp (half_pos Real.pi_pos)
    ((Complex.continuous_ofReal.comp_continuousOn
      (tw4TG2_continuousOn_theta hbound)).locallyIntegrableOn measurableSet_Ioi)
    (tw4TG2_theta_isBigO_atTop hbound) (tw4TG2_theta_isBigO_zero hdecay (s.re - 1))
    (sub_one_lt s.re)

/-- The Mellin transform of the theta series is entire. -/
lemma tw4TG2_mellin_theta_differentiable {c : ℕ → ℝ} {K : ℝ}
    (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    (hdecay : ∀ N : ℕ, (fun t : ℝ ↦ ∑' m : ℕ, c m * Real.exp (-Real.pi * m * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ)) :
    Differentiable ℂ
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ))) :=
  fun s => mellin_differentiableAt_of_isBigO_rpow_exp (half_pos Real.pi_pos)
    ((Complex.continuous_ofReal.comp_continuousOn
      (tw4TG2_continuousOn_theta hbound)).locallyIntegrableOn measurableSet_Ioi)
    (tw4TG2_theta_isBigO_atTop hbound) (tw4TG2_theta_isBigO_zero hdecay (s.re - 1))
    (sub_one_lt s.re)

/-- For `Re s > 0` and an absolutely convergent Dirichlet series, the Mellin transform of the
theta series is the Dirichlet series times `π ^ (-s) Γ(s)` (termwise integration). -/
lemma tw4TG2_mellin_theta_eq {c : ℕ → ℝ} {K : ℝ} (hbound : ∀ m : ℕ, |c m| ≤ K * m) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hc0 : c 0 = 0 := tw4TG2_c_zero hbound
  -- the Mellin transform as a sum
  have hmel : HasSum (fun n : ℕ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (c n : ℂ) /
        (((n : ℕ) : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin_pi_mul (a := fun n : ℕ => (c n : ℂ)) (q := fun n : ℕ => (n : ℝ))
      (fun n => ?_) hs (fun t ht => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl (show ((c 0 : ℝ) : ℂ) = 0 by rw [hc0, Complex.ofReal_zero])
      · exact Or.inr (show (0 : ℝ) < ((n : ℕ) : ℝ) from Nat.cast_pos.mpr hn)
    · have h := Complex.hasSum_ofReal.mpr
        (tw4TG2_summable_theta hbound (Set.mem_Ioi.mp ht)).hasSum
      have hfun : (fun n : ℕ => ((c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) =
          fun n : ℕ => (c n : ℂ) * ((Real.exp (-Real.pi * n * t) : ℝ) : ℂ) := by
        funext n
        rw [Complex.ofReal_mul]
      rw [hfun] at h
      exact h
    · refine hsum.norm.congr fun n => ?_
      show ‖LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n‖ =
        ‖((c n : ℝ) : ℂ)‖ / ((n : ℕ) : ℝ) ^ s.re
      rw [LSeries.norm_term_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [if_pos rfl, hc0, Complex.ofReal_zero, norm_zero, zero_div]
      · rw [if_neg hn.ne']
  -- the Dirichlet series
  have hL : HasSum (fun n : ℕ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
      LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n)
      ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * LSeries (fun n : ℕ ↦ (c n : ℂ)) s) :=
    hsum.hasSum.mul_left _
  have hfun : (fun n : ℕ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (c n : ℂ) /
        (((n : ℕ) : ℝ) : ℂ) ^ s) =
      fun n : ℕ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n := by
    funext n
    show (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (c n : ℂ) / (((n : ℕ) : ℝ) : ℂ) ^ s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [LSeries.term_zero, hc0, Complex.ofReal_zero, mul_zero, zero_div]
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_natCast, mul_div_assoc]
  rw [hfun] at hmel
  exact hmel.unique hL

/-- **An entire continuation from the rapid decay of the theta series at `0`.** If
`|c m| ≤ K * m`, the theta-type series `g t = ∑ c m * exp (-π m t)` is `O(t ^ N)` at `0` for
every `N`, and the Dirichlet series `∑ c m / m ^ s` converges absolutely on `Re s > 3 / 2`, then
this Dirichlet series extends to an entire function `L`. Here `L s = Λ s * π ^ s / Γ s`, where
`Λ` is the Mellin transform of `g`. -/
theorem exists_entire_of_decay (c : ℕ → ℝ) (K : ℝ) (hbound : ∀ m : ℕ, |c m| ≤ K * m)
    (hdecay : ∀ N : ℕ, (fun t : ℝ ↦ ∑' m : ℕ, c m * Real.exp (-Real.pi * m * t))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (N : ℝ))
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun m : ℕ ↦ (c m : ℂ)) s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun m : ℕ ↦ (c m : ℂ)) s := by
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ⟨fun s =>
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) s *
      (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹, ?_, ?_⟩
  · -- `L` is entire
    exact ((tw4TG2_mellin_theta_differentiable hbound hdecay).mul
      (differentiable_id.const_cpow (Or.inl hpic))).mul Complex.differentiable_one_div_Gamma
  · -- `L` is the Dirichlet series on the half-plane of absolute convergence
    intro s hs
    have hs0 : 0 < s.re := lt_trans (by norm_num) hs
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hpow : (Real.pi : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hpic h.1
    have key : ∀ a g l : ℂ, a ≠ 0 → g ≠ 0 → a⁻¹ * g * l * a * g⁻¹ = l := by
      intro a g l ha hg
      calc a⁻¹ * g * l * a * g⁻¹ = (a⁻¹ * a) * (g * g⁻¹) * l := by ring
        _ = l := by rw [inv_mul_cancel₀ ha, mul_inv_cancel₀ hg, one_mul, one_mul]
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-Real.pi * n * t) : ℝ) : ℂ)) s *
      (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ = _
    rw [tw4TG2_mellin_theta_eq hbound hs0 (hsum s hs), Complex.cpow_neg]
    exact key _ _ _ hpow hG

end OMATW

end tw4TG2_piece

section tw4ORD_piece

namespace OMATW



/-! ### ORD: an entire function that is not identically zero has a finite order at 1 -/

/-- An entire function that takes a nonzero value does not vanish identically near any point:
its analytic order is finite everywhere. -/
theorem tw4ORD_analyticOrderAt_ne_top {L : ℂ → ℂ} (hL : Differentiable ℂ L) {z : ℂ}
    (hz : L z ≠ 0) (w : ℂ) : analyticOrderAt L w ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ u in nhds w, L u = 0 := analyticOrderAt_eq_top.mp htop
  have hzero : Set.EqOn L 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u _ ↦ hL.analyticAt u)
      isPreconnected_univ (Set.mem_univ w) hev
  exact hz (hzero (Set.mem_univ z))

theorem order_eq_nat_of_entire {L : ℂ → ℂ} (hL : Differentiable ℂ L) {z : ℂ} (hz : L z ≠ 0) :
    ∃ k : ℕ, meromorphicOrderAt L 1 = k := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (tw4ORD_analyticOrderAt_ne_top hL hz 1)
  refine ⟨k, ?_⟩
  rw [(hL.analyticAt 1).meromorphicOrderAt_eq, ← hk]
  rfl

theorem exists_LSeries_ne_zero_of_summable {a : ℕ → ℂ} (ha1 : a 1 ≠ 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ LSeries a s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries a x) =ᶠ[Filter.atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · exact ha1 (h0 1 one_ne_zero)
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop, LSeries a x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ :=
    (hfreq.and_eventually (Filter.eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

/-- The first coefficient of each of the four base sequences is `1`. -/
theorem tw4ORD_baseCoeff_one (D : ℤ) : baseCoeff D 1 = 1 := by
  unfold baseCoeff
  split_ifs
  · exact OMACM.cmCoeff_one
  · exact OMACM8.cmTw_one
  · exact OMACM2.cm2Coeff_one
  · exact OMACM8.cm2Tw_one

theorem twCoeff_one (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) (n : ℤ) :
    twCoeff D n 1 = 1 := by
  -- the hypothesis on `D` is not needed: every branch of `baseCoeff` has first coefficient `1`
  have _ := hD
  unfold twCoeff
  rw [jacobiSym.one_right, tw4ORD_baseCoeff_one, mul_one]

end OMATW

end tw4ORD_piece

namespace OMATW

/-! ## Glue (coordinator) -/

theorem cast_fun_eq (c : ℕ → ℤ) :
    (fun m : ℕ ↦ (((c m : ℤ) : ℝ) : ℂ)) = fun m : ℕ ↦ ((c m : ℤ) : ℂ) := by
  funext m
  simp

/-- The Dirichlet series of the twisted coefficients converges absolutely on `Re s > 3/2` and
extends to an entire function. -/
theorem exists_entire_twCoeff (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ))
    (n : ℤ) (hn : n ≠ 0) :
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) s) ∧
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) s := by
  obtain ⟨M, φa, φb, hM, ha, hb, hrep⟩ := twCoeff_eq_latticeCoeff D hD n hn
  have hfun : (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) =
      fun m : ℕ ↦ ((latticeCoeff φa φb m : ℤ) : ℂ) := by
    funext m
    rw [hrep m]
  obtain ⟨K, hK⟩ := latticeCoeff_bound M hM φa φb ha hb
  obtain ⟨L, hLd, hLe⟩ := exists_entire_of_decay (fun m : ℕ ↦ ((latticeCoeff φa φb m : ℤ) : ℝ)) K hK
    (latticeTheta_isBigO_zero M hM φa φb ha hb)
    (fun s hs ↦ by
      rw [cast_fun_eq]
      exact lseriesSummable_latticeCoeff M hM φa φb ha hb hs)
  refine ⟨fun s hs ↦ ?_, L, hLd, fun s hs ↦ ?_⟩
  · rw [hfun]
    exact lseriesSummable_latticeCoeff M hM φa φb ha hb hs
  · rw [hLe s hs, cast_fun_eq, hfun]

/-- **The Hasse-Weil conjecture for the curve `y² = x³ - D n² x`**, for `D = ±1, ±2, ±4, ±8` and `n`
odd and squarefree: its L-function has an entire continuation, of finite order at `s = 1`. -/
theorem hasseWeil_ETw (D : ℤ) (hD : D ∈ ({1, -1, 2, -2, 4, -4, 8, -8} : Finset ℤ)) (n : ℤ)
    (hn : Squarefree n) (hodd : Odd n) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (ETw D n) L ∧ meromorphicOrderAt L 1 = k := by
  obtain ⟨hsum, L, hLd, hLe⟩ := exists_entire_twCoeff D hD n hn.ne_zero
  obtain ⟨z, hz, hz0⟩ := exists_LSeries_ne_zero_of_summable
    (a := fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) (by simp [twCoeff_one D hD n]) hsum
  obtain ⟨k, hk⟩ := order_eq_nat_of_entire hLd (z := z) (by rw [hLe z hz]; exact hz0)
  refine ⟨L, k, hLd, ⟨fun x ↦ (hLd.analyticAt x).meromorphicAt, fun s hs ↦ ?_⟩, hk⟩
  rw [hLe s hs]
  show LSeries (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) s = LSeries ((↑) ∘ (ETw D n).LFunction) s
  congr 1
  funext m
  simp [LFunction_ETw D hD n hn hodd m]

/-- **The Hasse-Weil conjecture for every congruent number curve `y² = x³ - N² x`**, `N` squarefree. -/
theorem hasseWeil_congruentNumberCurve (N : ℕ) (hN : Squarefree N) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation
        (⟨0, 0, 0, ((-((N : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) L ∧
      meromorphicOrderAt L 1 = k := by
  rcases Nat.even_or_odd N with hev | hodd
  · obtain ⟨n, rfl⟩ := hev
    have hsq : Squarefree ((n : ℤ)) := by
      have h2 : Squarefree n := Squarefree.squarefree_of_dvd ⟨2, by ring⟩ hN
      exact Int.squarefree_natCast.mpr h2
    have hnodd : Odd (n : ℤ) := by
      by_contra hne
      have hne' : Even n := by
        rcases Nat.even_or_odd n with h | h
        · exact h
        · exact absurd (by exact_mod_cast h) hne
      obtain ⟨k, rfl⟩ := hne'
      have h4 : (2 : ℕ) * 2 ∣ k + k + (k + k) := ⟨k, by ring⟩
      exact absurd (hN 2 h4) (by decide)
    have h := hasseWeil_ETw 4 (by decide) n hsq hnodd
    have e : (ETw 4 n) = (⟨0, 0, 0, ((-(((n + n : ℕ) : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ :
        WeierstrassCurve.Affine ℚ) := by
      have : (4 * (n : ℤ) ^ 2) = ((n + n : ℕ) : ℤ) ^ 2 := by push_cast; ring
      simp only [ETw, this]
    rw [← e]
    exact h
  · have hsq : Squarefree ((N : ℤ)) := Int.squarefree_natCast.mpr hN
    have h := hasseWeil_ETw 1 (by decide) N hsq (by exact_mod_cast hodd)
    have e : (ETw 1 N) = (⟨0, 0, 0, ((-((N : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ :
        WeierstrassCurve.Affine ℚ) := by
      simp only [ETw, one_mul]
    rw [← e]
    exact h

end OMATW

/-!
The Hasse-Weil conjecture for every elliptic curve over the rationals with j-invariant 1728

Main result: `OMAQR.hasseWeil_j1728`. For an integer `a` that is not divisible by a fourth power
of a prime, the L-function of the curve `y² = x³ + a x` has an entire continuation, of finite
order at `s = 1`. The same holds for `y² = x³ + a x` with any nonzero rational number `a`
(`OMAQR.leadH_hasseWeil_j1728_rat`) and for every elliptic curve over the rationals whose
`j`-invariant is `1728` (`OMAQR.leadH_hasseWeil_of_j_eq_1728`).

Outline (every declaration is in the namespace `OMAQR`; helper names start with `leadH_`).

* Stage S1 (`leadH_IsTwist`, `leadH_Sum`, `leadH_Good`, `leadH_coeff`, `leadH_trace_eq`,
  `leadH_LFunction_eq`, `leadH_hasseWeil_of_good`). A quartic Hecke character of `a` is a function
  `ε` on the Gaussian integers, with values in `{0, 1, i, -1, -i}`, that is multiplicative on the
  index set (real part `1` modulo `4`, even imaginary part), compatible with conjugation,
  periodic, zero at the primes dividing `a`, equal to `1` at `-p` for a prime `p ≡ 3 (mod 4)` not
  dividing `a`, and such that `ε(π) * a ^ ((p - 1) / 4) ≡ 1` modulo `π` at a Gaussian prime
  `π = A + B i` of norm `p` not dividing `a` (`leadH_Good a ε`). Given such an `ε`, the
  coefficients of the L-function are the sums over the Gaussian integers `α` of norm `m` in the
  index set of the real parts of `ε(α) * α`; this is a lattice sum with periodic weights, and the
  library gives the entire continuation.
* Stage S2 (`leadH_good_one`, `leadH_good_mul`, `leadH_good_neg_one`, `leadH_good_two`,
  `leadH_good_of_primes`). Characters multiply: it is enough to treat `-1`, `2` and, for every odd
  prime `q`, the number `q* = ± q` with `q* ≡ 1 (mod 4)`.
* Stages S3 and S4 (`leadH_lift`, `leadH_chi`, `leadH_jacobiSum`, `leadH_gaussSum_pow_four`,
  `leadH_gauss_one`, `leadH_gauss_three`, `leadH_recip_K`, `leadH_Lam`, `leadH_epsQ`,
  `leadH_epsQ_eq`, `leadH_good_prime`). The quartic reciprocity law for a rational odd prime `q`
  and a Gaussian prime `π` of norm `p`: the quartic residue character `χ` modulo `π` is a
  multiplicative character of `ZMod p` with values in the Gaussian integers; its Jacobi sum
  `J(χ, χ)` is `± π`; in the algebraic closure of `ZMod q` the Gauss sum `g` of `χ` satisfies
  `g ^ 4 = p * J ^ 2` and the Frobenius relation `χ ^ q (q) * g ^ q = g(χ ^ q)`, which gives the
  value of `χ` at `q*` in terms of `π` modulo `q`.
* Stage S5 (`leadH_exists_good`, `leadH_LFunction_j1728`, `hasseWeil_j1728`).
* Complements (`leadH_LFunction_eq_latticeCoeff`, `leadH_card_point`, `leadH_epsQ_spec`,
  `leadH_quartic_reciprocity`).
* Isomorphic curves (`leadH_localPolynomial_of_additive`, `leadH_localPolynomial_two`,
  `leadH_LFunction_eq_of_variableChange`, `leadH_hasseWeil_of_variableChange`,
  `leadH_hasseWeil_j1728_rat`, `leadH_exists_variableChange_of_j_eq_1728`,
  `leadH_hasseWeil_of_j_eq_1728`, `leadH_exists_hasAnalyticContinuation_of_j_eq_1728`,
  `leadH_LFunction_of_j_eq_1728`, `leadH_lseriesSummable_of_j_eq_1728`). The lemmas of the
  library on minimal equations allow a variable change, so the same coefficients are obtained
  for every curve that is isomorphic to some `y² = x³ + b x`, that is for every elliptic curve
  over the rationals with `j`-invariant `1728`.
* An explicit character (`leadH_epsPrime`, `leadH_epsNat`, `leadH_eps`, `leadH_good_eps`,
  `leadH_eps_periodic`, `leadH_LFunction_j1728_explicit`,
  `leadH_LFunction_eq_latticeCoeff_explicit`, `leadH_LFunction_of_j_eq_1728_explicit`): the
  product over the prime factorisation of `a` of the characters of the prime factors, of period
  `8 * |a|`.
-/

namespace OMAQR

open OMACM2

/-! ## Module LeadHA -/

/-!
Stage S1a: Hecke sums over the Gaussian integers for a general twist

The index set is the set of the Gaussian integers `α` with `α.re % 4 = 1` and `α.im % 2 = 0`
(every Gaussian integer of odd norm has exactly one associate of this form); the elements of norm
`n` form the finite set `OMACM2.cm2E_Set n` of the library. For a function `ψ` on the Gaussian
integers that is multiplicative on the index set and compatible with conjugation
(`leadH_IsTwist ψ`), the sums `leadH_Sum ψ n = ∑ α ∈ cm2E_Set n, ψ α` are multiplicative in `n`,
they are rational integers, and they satisfy Hecke's relations at the powers of a prime. This
generalises the package `cm2E` of the library, which is the case `ψ α = i ^ (α.im / 2) * α`.
-/

/-- A twist: a function on the Gaussian integers that is multiplicative on the index set
(real part `1` modulo `4`, even imaginary part) and compatible with conjugation there. -/
structure leadH_IsTwist (ψ : GaussianInt → GaussianInt) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ψ (α * β) = ψ α * ψ β
  star : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ψ (star α) = star (ψ α)

/-- The sum of the twists of the elements of norm `n` of the index set. -/
noncomputable def leadH_Sum (ψ : GaussianInt → GaussianInt) (n : ℕ) : GaussianInt :=
  ∑ α ∈ cm2E_Set n, ψ α

/-- The twist of a product of two elements of the sets. -/
lemma leadH_psi_mul_mem {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    {β γ : GaussianInt} (hβ : β ∈ cm2E_Set m) (hγ : γ ∈ cm2E_Set n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [cm2E_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

/-- The twist of a power of an element of the sets. -/
lemma leadH_psi_pow {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {n : ℕ}
    {β : GaussianInt} (hβ : β ∈ cm2E_Set n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, leadH_psi_mul_mem hψ (cm2E_pow_mem hβ k) hβ, ih]

/-- The sum of the twists of the elements of norm `n` is a rational integer. -/
lemma leadH_sum_im {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) (n : ℕ) :
    (leadH_Sum ψ n).im = 0 := by
  rw [leadH_Sum, cm2E_im_sum]
  have h : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = ∑ α ∈ cm2E_Set n, (ψ α).im := by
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
  have h2 : ∑ α ∈ cm2E_Set n, (ψ (star α)).im = -∑ α ∈ cm2E_Set n, (ψ α).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hψ.star α (cm2E_mem_set.mp hα).2.1 (cm2E_mem_set.mp hα).2.2, Zsqrtd.im_star]
  omega

/-- The sum vanishes unless `n` is `1` modulo `4`. -/
lemma leadH_sum_eq_zero (ψ : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_Sum ψ n = 0 := by
  rw [leadH_Sum, cm2E_set_eq_empty h, Finset.sum_empty]

/-- The sum over the elements of norm `1` is `1`. -/
lemma leadH_sum_one {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) :
    leadH_Sum ψ 1 = 1 := by
  rw [leadH_Sum, cm2E_set_one, Finset.sum_singleton, hψ.one]

/-- The sums are multiplicative for coprime arguments. -/
lemma leadH_sum_mul {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : leadH_Sum ψ (m * n) = leadH_Sum ψ m * leadH_Sum ψ n := by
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
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun γ hγ =>
    leadH_psi_mul_mem hψ hβ hγ

/-- For a prime `p = 3 mod 4` the elements of norm `p ^ (j + 2)` are `-p` times those of norm
`p ^ j`. -/
lemma leadH_sum_three {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    leadH_Sum ψ (p ^ (j + 2)) = ψ (-(p : GaussianInt)) * leadH_Sum ψ (p ^ j) := by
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
  unfold leadH_Sum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hpp hβ]

/-- The formula for the sums at the powers of a prime that is the norm of an element `w` of the
index set. -/
lemma leadH_sum_succ {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + star (ψ w) * leadH_Sum ψ (p ^ k) := by
  have hs : star w ∈ cm2E_Set p := cm2E_star_mem hw
  have hsprime : Prime (star w) := cm2E_prime_of_norm hp (cm2E_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cm2E_Set (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cm2E_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cm2E_Set (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold leadH_Sum
  rw [cm2E_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    leadH_psi_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadH_psi_mul_mem hψ hs hβ, hψ.star w (cm2E_mem_set.mp hw).2.1 (cm2E_mem_set.mp hw).2.2]

/-- The sum for a prime `p` is the trace of the twist of any element of the sets of norm `p`. -/
lemma leadH_sum_prime {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) :
    leadH_Sum ψ p = ψ w + star (ψ w) := by
  have hs := leadH_sum_succ hψ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, leadH_sum_one hψ, mul_one] at hs
  exact hs

/-- The recurrence for the sums at the powers of a prime `p` which is a norm from the sets. -/
lemma leadH_sum_rec {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 2)) =
      (ψ w + star (ψ w)) * leadH_Sum ψ (p ^ (k + 1))
        - (ψ w * star (ψ w)) * leadH_Sum ψ (p ^ k) := by
  have h1 : leadH_Sum ψ (p ^ (k + 2)) =
      ψ w ^ (k + 2) + star (ψ w) * leadH_Sum ψ (p ^ (k + 1)) :=
    leadH_sum_succ hψ hp hw (k + 1)
  have h2 := leadH_sum_succ hψ hp hw k
  linear_combination h1 + (-(ψ w)) * h2

/-- If the twist vanishes at an element `w` of prime norm `p`, the sums vanish at the powers of
`p`. -/
lemma leadH_sum_pow_eq_zero {ψ : GaussianInt → GaussianInt} (hψ : leadH_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cm2E_Set p) (h0 : ψ w = 0) (k : ℕ) :
    leadH_Sum ψ (p ^ (k + 1)) = 0 := by
  rw [leadH_sum_succ hψ hp hw k, h0, star_zero, zero_mul, add_zero, zero_pow (Nat.succ_ne_zero k)]

/-- The pair `(A, B)` as an element of the set of norm `A ^ 2 + B ^ 2`. -/
lemma leadH_mk_mem {p : ℕ} {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (h : A ^ 2 + B ^ 2 = p) : (⟨A, B⟩ : GaussianInt) ∈ cm2E_Set p := by
  rw [cm2E_mem_set]
  refine ⟨?_, hA, hB⟩
  rw [Zsqrtd.norm_def]
  simp only
  linarith

/-- A prime `p = 1 mod 4` is `A ^ 2 + B ^ 2` with `A = 1 mod 4` and `B` even. -/
lemma leadH_exists_sq_add_sq {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ A B : ℤ, A % 4 = 1 ∧ B % 2 = 0 ∧ A ^ 2 + B ^ 2 = p := by
  obtain ⟨w, hw⟩ := cm2E_exists_mem_prime hp h1
  rw [cm2E_mem_set, Zsqrtd.norm_def] at hw
  exact ⟨w.re, w.im, hw.2.1, hw.2.2, by linarith [hw.1]⟩

/-! ## Module LeadHB -/

/-!
Stage S1b: from a quartic Hecke character to the Hasse-Weil conjecture for `y² = x³ + a x`

`leadH_Good a ε` says that the function `ε` on the Gaussian integers, with values in
`{0, 1, i, -1, -i}`, is the quartic Hecke character attached to the curve `y² = x³ + a x`:
it is multiplicative on the index set (real part `1` modulo `4`, even imaginary part),
compatible with conjugation, periodic, it vanishes at the primes dividing `a`, and at a prime
element `A + B i` of norm `p` not dividing `a` it is the inverse of the quartic residue symbol of
`a`: `ε (A + B i) * a ^ ((p - 1) / 4) ≡ 1` modulo `A + B i` (stated in `ZMod p`).

The main result is `leadH_hasseWeil_of_good`: if such an `ε` exists and `a` is not divisible by
a fourth power of a prime, then the L-function of `y² = x³ + a x` has an entire continuation.
-/

/-- The quartic Hecke character attached to the curve `y² = x³ + a x`. -/
structure leadH_Good (a : ℤ) (ε : GaussianInt → GaussianInt) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → β.re % 4 = 1 → β.im % 2 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : GaussianInt, α.re % 4 = 1 → α.im % 2 = 0 → ε (star α) = star (ε α)
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 0) ∧ (¬ (p : ℤ) ∣ a → ε (-(p : GaussianInt)) = 1)
  split : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ A B : ℤ, A % 4 = 1 → B % 2 = 0 →
    A ^ 2 + B ^ 2 = p →
    ((p : ℤ) ∣ a → ε ⟨A, B⟩ = 0) ∧
    (¬ (p : ℤ) ∣ a → ε ⟨A, B⟩ * star (ε ⟨A, B⟩) = 1 ∧
      (((ε ⟨A, B⟩).re * A + (ε ⟨A, B⟩).im * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) =
        (A : ZMod p))

/-- The twist attached to `ε`. -/
def leadH_psi (ε : GaussianInt → GaussianInt) (α : GaussianInt) : GaussianInt := ε α * α

/-- The coefficients attached to `ε`: the sum of the real parts of `ε α * α` over the elements
`α` of norm `n` of the index set. -/
noncomputable def leadH_coeff (ε : GaussianInt → GaussianInt) (n : ℕ) : ℤ :=
  (leadH_Sum (leadH_psi ε) n).re

/-- The twist attached to a quartic Hecke character is a twist. -/
lemma leadH_isTwist {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_IsTwist (leadH_psi ε) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leadH_psi
    rw [hε.one, one_mul]
  · intro α β h1 h2 h3 h4
    unfold leadH_psi
    rw [hε.mul α β h1 h2 h3 h4]
    ring
  · intro α h1 h2
    unfold leadH_psi
    rw [hε.conj α h1 h2, star_mul']

/-! ### The coefficients -/

lemma leadH_coeff_zero (ε : GaussianInt → GaussianInt) : leadH_coeff ε 0 = 0 := by
  unfold leadH_coeff
  rw [leadH_sum_eq_zero _ (by norm_num), Zsqrtd.re_zero]

lemma leadH_coeff_eq_zero (ε : GaussianInt → GaussianInt) {n : ℕ} (h : n % 4 ≠ 1) :
    leadH_coeff ε n = 0 := by
  unfold leadH_coeff
  rw [leadH_sum_eq_zero _ h, Zsqrtd.re_zero]

lemma leadH_coeff_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    leadH_coeff ε 1 = 1 := by
  unfold leadH_coeff
  rw [leadH_sum_one (leadH_isTwist hε), Zsqrtd.re_one]

lemma leadH_coeff_mul {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) {m n : ℕ}
    (h : m.Coprime n) : leadH_coeff ε (m * n) = leadH_coeff ε m * leadH_coeff ε n := by
  unfold leadH_coeff
  rw [leadH_sum_mul (leadH_isTwist hε) h, Zsqrtd.re_mul, leadH_sum_im (leadH_isTwist hε)]
  ring

lemma leadH_coeff_two_pow (ε : GaussianInt → GaussianInt) (j : ℕ) :
    leadH_coeff ε (2 ^ (j + 1)) = 0 := by
  apply leadH_coeff_eq_zero
  rw [pow_succ]
  omega

/-- The coefficients vanish at the powers of an odd prime dividing `a`. -/
lemma leadH_coeff_prime_pow_of_dvd {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 1)) = 0 := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have h0 : leadH_psi ε ⟨A, B⟩ = 0 := by
      unfold leadH_psi
      rw [(hε.split p hp h1 A B hA hB hAB).1 hpa, zero_mul]
    unfold leadH_coeff
    rw [leadH_sum_pow_eq_zero hψ hp (leadH_mk_mem hA hB hAB) h0 j, Zsqrtd.re_zero]
  · have h0 : leadH_psi ε (-(p : GaussianInt)) = 0 := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).1 hpa, zero_mul]
    have hall : ∀ k : ℕ, leadH_Sum (leadH_psi ε) (p ^ (k + 1)) = 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero =>
        rw [zero_add, pow_one]
        exact leadH_sum_eq_zero _ (by omega)
      | one => rw [leadH_sum_three hψ hp h3 0, h0, zero_mul]
      | more k _ _ => rw [leadH_sum_three hψ hp h3 (k + 1), h0, zero_mul]
    unfold leadH_coeff
    rw [hall j, Zsqrtd.re_zero]

/-- The coefficient at a prime `p = 1 mod 4`. -/
lemma leadH_coeff_prime_one {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) :
    leadH_coeff ε p = 2 * ((ε ⟨A, B⟩).re * A - (ε ⟨A, B⟩).im * B) := by
  unfold leadH_coeff
  rw [leadH_sum_prime (leadH_isTwist hε) hp (leadH_mk_mem hA hB hAB)]
  unfold leadH_psi
  simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_mul]
  ring

/-- The recursion at the powers of an odd prime not dividing `a`. -/
lemma leadH_coeff_prime_pow {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) (j : ℕ) :
    leadH_coeff ε (p ^ (j + 2)) =
      leadH_coeff ε p * leadH_coeff ε (p ^ (j + 1)) - (p : ℤ) * leadH_coeff ε (p ^ j) := by
  have hψ := leadH_isTwist hε
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    have hw := leadH_mk_mem hA hB hAB
    have hu := ((hε.split p hp h1 A B hA hB hAB).2 hpa).1
    have hnorm : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, (cm2E_mem_set.mp hw).1]
      exact Int.cast_natCast p
    have h3 : leadH_psi ε ⟨A, B⟩ * star (leadH_psi ε ⟨A, B⟩) = (p : GaussianInt) := by
      unfold leadH_psi
      rw [star_mul']
      linear_combination (⟨A, B⟩ * star (⟨A, B⟩ : GaussianInt)) * hu + hnorm
    unfold leadH_coeff
    rw [leadH_sum_rec hψ hp hw j, h3, leadH_sum_prime hψ hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : leadH_coeff ε p = 0 := leadH_coeff_eq_zero ε (by omega)
    have h1 : leadH_psi ε (-(p : GaussianInt)) = -(p : GaussianInt) := by
      unfold leadH_psi
      rw [(hε.inert p hp h3).2 hpa, one_mul]
    rw [h0, zero_mul, zero_sub]
    unfold leadH_coeff
    rw [leadH_sum_three hψ hp h3 j, h1]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

/-! ### The trace of Frobenius -/

/-- The trace of Frobenius of `y² = x³ + a x` modulo a prime `p = A² + B²` (with `A = 1 mod 4`
and `B` even) not dividing `a`, in terms of the unit `x + y i` such that
`(x + y i) * a ^ ((p - 1) / 4) ≡ 1` modulo `A + B i`: it is twice the real part of
`(x + y i) * (A + B i)`. -/
theorem leadH_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) (x y : ℤ) (hxy : x ^ 2 + y ^ 2 = 1)
    (hres : ((x * A + y * B : ℤ) : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * (x * A - y * B) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr ha
  -- the trace is twice a number from a decomposition of `p` as a sum of two squares
  obtain ⟨A', B', hAB', hN⟩ := (OMACM8.cm8CntA_card_point_gen p hp2 (-a) hd).2 hp
  rw [neg_neg] at hN
  -- its image in `ZMod p`
  have ht := cm2C_trace_eq p hp (-a) hd
  rw [neg_neg, Int.cast_neg, neg_neg] at ht
  have e1 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A' := by
    rw [hN]
    ring
  rw [e1] at ht ⊢
  -- the reference curve `y² = x³ - 4 x`
  have ht4 := cm2C_trace_W4 p hp
  have e4 : (p : ℤ) + 1 - (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * A := by
    have h4 := OMACM8.trace_W4 p hp2
    rw [OMACM.cmCoeff_prime_one (Fact.out : p.Prime) hp A B hA hB hAB] at h4
    exact h4
  rw [e4, OMACM8.cm8CntA_neg_four_pow p hp, mul_one] at ht4
  rw [← ht4] at ht
  push_cast at ht hres
  -- `A` is nonzero modulo `p`
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hE0 : (x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hres
    exact hA0 hres.symm
  have hxyp : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod p)) hxy
    push_cast at this
    exact this
  -- the congruence
  have key : (A' : ZMod p) = ((x * A - y * B : ℤ) : ZMod p) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero h2 hE0)
    linear_combination ((x : ZMod p) * (A : ZMod p) + (y : ZMod p) * (B : ZMod p)) * ht +
      2 * (A : ZMod p) * hres - 2 * (A : ZMod p) ^ 2 * hxyp + 2 * (y : ZMod p) ^ 2 * hABp
  have hsq : (x * A - y * B) ^ 2 + (x * B + y * A) ^ 2 = (p : ℤ) := by
    rw [← hAB]
    linear_combination (A ^ 2 + B ^ 2) * hxy
  rw [cm2K_eq_of_intCast_eq hp5 hAB' hsq key]

/-- The coefficient at an odd prime not dividing `a` is the trace of Frobenius. -/
lemma leadH_coeff_prime {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = leadH_coeff ε p := by
  have hp : p.Prime := Fact.out
  have ha : (a : ZMod p) ≠ 0 := OMATW.tw4A2_intCast_ne_zero hpa
  rcases OMACM8.cm8CntA_mod_four p hp2 with h1 | h3
  · obtain ⟨A, B, hA, hB, hAB⟩ := leadH_exists_sq_add_sq hp h1
    obtain ⟨hu, hres⟩ := (hε.split p hp h1 A B hA hB hAB).2 hpa
    have hxy : (ε ⟨A, B⟩).re ^ 2 + (ε ⟨A, B⟩).im ^ 2 = 1 := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
      linarith
    rw [leadH_coeff_prime_one hε hp hA hB hAB]
    exact leadH_trace_eq p h1 a ha A B hA hB hAB _ _ hxy hres
  · have hd : (((-a : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg]
      exact neg_ne_zero.mpr ha
    have hN := (OMACM8.cm8CntA_card_point_gen p hp2 (-a) hd).1 h3
    rw [neg_neg] at hN
    rw [hN, leadH_coeff_eq_zero ε (by omega)]
    ring

/-! ### The coefficients of the L-function -/

/-- The coefficients of the L-function of `y² = x³ + a x` are the coefficients attached to a
quartic Hecke character of `a`, if `a` is not divisible by a fourth power of a prime. -/
theorem leadH_LFunction_eq (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a)
    {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) (m : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction m = leadH_coeff ε m := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 2 Nat.prime_two (dvd_zero _)
  have h16 : ¬ (16 : ℤ) ∣ a := by
    intro h
    exact ha 2 Nat.prime_two (by norm_num; exact h)
  haveI hE : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic :=
    OMATW.tw4A2_isElliptic a ha0
  have hmult := OMAHecke.isMultiplicative_LFunction
    ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) : WeierstrassCurve ℚ)
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨leadH_coeff ε, leadH_coeff_zero ε⟩ : ArithmeticFunction ℤ) :=
    ⟨leadH_coeff_one hε, fun {m₁ m₂} h ↦ leadH_coeff_mul hε h⟩
  have key : ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction :
      ArithmeticFunction ℤ) = ⟨leadH_coeff ε, leadH_coeff_zero ε⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction (p ^ i) =
      leadH_coeff ε (p ^ i)
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hp2 : p = 2
    · -- the prime `2`
      subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
      · rw [leadH_coeff_two_pow]
        exact OMACM8.cm8P2b_LFunction_two_pow a h16 j
    · by_cases hpa : (p : ℤ) ∣ a
      · -- an odd prime dividing `a`: additive reduction
        rcases i with _ | j
        · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        · rw [leadH_coeff_prime_pow_of_dvd hε hpp hp2 hpa j]
          exact OMATW.LFunction_prime_pow_of_additive a p hpp hp2 hpa (ha p hpp) j
      · -- an odd prime not dividing `a`: good reduction
        have hΔ : ¬ (p : ℤ) ∣ (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ := by
          rw [OMATW.tw4A2_Δ]
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
          intro h
          rcases hpZ.dvd_or_dvd h with h | h
          · exact OMACM8.not_dvd_two_pow hpp hp2 (d := -64) 6 (Or.inr (by norm_num)) h
          · exact hpa (hpZ.dvd_of_dvd_pow h)
        have hb := OMAAE.bridge (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)
          ⟨0, 0, 0, a, 0⟩ 1 (by rw [one_smul, OMATW.tw4A2_map_eq]) p hpp hΔ
        have h1 : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction p =
            leadH_coeff ε p := by
          rw [hb.1, leadH_coeff_prime hε p hp2 hpa]
        induction i using Nat.twoStepInduction with
        | zero => rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        | one => rw [pow_one, h1]
        | more j ih0 ih1 =>
          rw [hb.2 j, leadH_coeff_prime_pow hε hpp hp2 hpa j, ih0, ih1, h1]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f m) key

/-! ## Module LeadHC -/

/-!
Stage S1c: the lattice form of the coefficients and the entire continuation

The coefficients attached to a quartic Hecke character `ε` are a lattice sum with periodic
weights (`leadH_coeff_eq_latticeCoeff`, `leadH_isPeriodic2_phiA`, `leadH_isPeriodic2_phiB`), so
that the analytic results of the library on such sums apply: `leadH_hasseWeil_of_good`.
-/

/-- The weight of the first coordinate: the real part of `ε (u + v i)` on the index set. -/
def leadH_phiA (ε : GaussianInt → GaussianInt) (u v : ℤ) : ℤ :=
  if u % 4 = 1 ∧ v % 2 = 0 then (ε ⟨u, v⟩).re else 0

/-- The weight of the second coordinate: minus the imaginary part of `ε (u + v i)` on the index
set. -/
def leadH_phiB (ε : GaussianInt → GaussianInt) (u v : ℤ) : ℤ :=
  if u % 4 = 1 ∧ v % 2 = 0 then -(ε ⟨u, v⟩).im else 0

/-- The coefficients attached to `ε` are a lattice sum. -/
lemma leadH_coeff_eq_latticeCoeff (ε : GaussianInt → GaussianInt) (m : ℕ) :
    leadH_coeff ε m = OMATW.latticeCoeff (leadH_phiA ε) (leadH_phiB ε) m := by
  unfold leadH_coeff leadH_Sum OMATW.latticeCoeff
  rw [cm2E_re_sum]
  unfold cm2E_Set
  rw [Finset.sum_image (by
    intro x _ y _ h
    exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h))]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold leadH_phiA leadH_phiB leadH_psi
  by_cases h1 : v.1 ^ 2 + v.2 ^ 2 = m
  · by_cases h2 : v.1 % 4 = 1 ∧ v.2 % 2 = 0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, if_pos h2]
      simp only [Zsqrtd.re_mul]
      ring
    · rw [if_neg (fun h ↦ h2 h.2), if_pos h1, if_neg h2, if_neg h2]
      ring
  · rw [if_neg (fun h ↦ h1 h.1), if_neg h1]

/-- The first weight is periodic. -/
lemma leadH_isPeriodic2_phiA {ε : GaussianInt → GaussianInt} {M : ℕ}
    (hper : ∀ u v k : ℤ, ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩) :
    OMATW.IsPeriodic2 (4 * M) (leadH_phiA ε) := by
  intro u v
  have hM : ((4 * M : ℕ) : ℤ) = M * 4 := by
    push_cast
    ring
  rw [hM]
  unfold leadH_phiA
  constructor
  · rw [(hper u v 4).1]
    have h : (u + (M : ℤ) * 4) % 4 = u % 4 := by omega
    rw [h]
  · rw [(hper u v 4).2]
    have h : (v + (M : ℤ) * 4) % 2 = v % 2 := by omega
    rw [h]

/-- The second weight is periodic. -/
lemma leadH_isPeriodic2_phiB {ε : GaussianInt → GaussianInt} {M : ℕ}
    (hper : ∀ u v k : ℤ, ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩) :
    OMATW.IsPeriodic2 (4 * M) (leadH_phiB ε) := by
  intro u v
  have hM : ((4 * M : ℕ) : ℤ) = M * 4 := by
    push_cast
    ring
  rw [hM]
  unfold leadH_phiB
  constructor
  · rw [(hper u v 4).1]
    have h : (u + (M : ℤ) * 4) % 4 = u % 4 := by omega
    rw [h]
  · rw [(hper u v 4).2]
    have h : (v + (M : ℤ) * 4) % 2 = v % 2 := by omega
    rw [h]

/-- **Stage S1.** If the integer `a` is not divisible by a fourth power of a prime and has a
quartic Hecke character, then the L-function of `y² = x³ + a x` has an entire continuation, of
finite order at `s = 1`. -/
theorem leadH_hasseWeil_of_good (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a)
    {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation
        (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) L ∧
      meromorphicOrderAt L 1 = k := by
  obtain ⟨M, hM, hper⟩ := hε.periodic
  have hM4 : 0 < 4 * M := by omega
  have hpa := leadH_isPeriodic2_phiA hper
  have hpb := leadH_isPeriodic2_phiB hper
  have hrep := leadH_coeff_eq_latticeCoeff ε
  obtain ⟨K, hK⟩ := OMATW.latticeCoeff_bound (4 * M) hM4 _ _ hpa hpb
  have hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable
      (fun m : ℕ ↦ ((OMATW.latticeCoeff (leadH_phiA ε) (leadH_phiB ε) m : ℤ) : ℂ)) s :=
    fun s hs ↦ OMATW.lseriesSummable_latticeCoeff (4 * M) hM4 _ _ hpa hpb hs
  obtain ⟨L, hLd, hLe⟩ := OMATW.exists_entire_of_decay
    (fun m : ℕ ↦ ((OMATW.latticeCoeff (leadH_phiA ε) (leadH_phiB ε) m : ℤ) : ℝ)) K hK
    (OMATW.latticeTheta_isBigO_zero (4 * M) hM4 _ _ hpa hpb)
    (fun s hs ↦ by
      rw [OMATW.cast_fun_eq]
      exact hsum s hs)
  obtain ⟨z, hz, hz0⟩ := OMATW.exists_LSeries_ne_zero_of_summable
    (a := fun m : ℕ ↦ ((OMATW.latticeCoeff (leadH_phiA ε) (leadH_phiB ε) m : ℤ) : ℂ))
    (by simp [← hrep, leadH_coeff_one hε]) hsum
  obtain ⟨k, hk⟩ := OMATW.order_eq_nat_of_entire hLd (z := z) (by
    rw [hLe z hz, OMATW.cast_fun_eq]
    exact hz0)
  refine ⟨L, k, hLd, ⟨fun x ↦ (hLd.analyticAt x).meromorphicAt, fun s hs ↦ ?_⟩, hk⟩
  rw [hLe s hs, OMATW.cast_fun_eq]
  show LSeries (fun m : ℕ ↦ ((OMATW.latticeCoeff (leadH_phiA ε) (leadH_phiB ε) m : ℤ) : ℂ)) s =
    LSeries ((↑) ∘ (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction) s
  congr 1
  funext m
  simp [leadH_LFunction_eq a ha hε m, hrep m]

/-! ## Module LeadHD -/

/-!
Stage S2: multiplicativity in `a`, the characters of `1`, `-1` and `2`

* `leadH_good_one`: the trivial character is the quartic Hecke character of `1`;
* `leadH_good_mul`: the product of the characters of `a` and `b` is the character of `a * b`;
* `leadH_good_neg_one`: the character of `-1` is `(-1) ^ (B / 2)` at `A + B i`;
* `leadH_good_two`: the character of `2` is `(-i) ^ (B / 2)` at `A + B i` (from the quartic
  character of `2` of the library, `OMACM2.two_pow_quarter`);
* `leadH_good_of_primes`: if every odd prime `q` has a character for `q` or for `-q`, then
  every nonzero integer has a character.
-/

/-- A prime does not divide `1`. -/
lemma leadH_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The trivial character is the quartic Hecke character of `1`. -/
theorem leadH_good_one : leadH_Good 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, fun p hp _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp),
      fun _ ↦ rfl⟩, fun p hp _ A B _ _ _ ↦ ⟨fun h ↦ absurd h (leadH_not_dvd_one hp), fun _ ↦ ?_⟩⟩
  refine ⟨by rw [star_one, one_mul], ?_⟩
  simp

/-- The product of the quartic Hecke characters of `a` and `b` is that of `a * b`. -/
theorem leadH_good_mul {a b : ℤ} {ε₁ ε₂ : GaussianInt → GaussianInt} (h₁ : leadH_Good a ε₁)
    (h₂ : leadH_Good b ε₂) : leadH_Good (a * b) (fun α ↦ ε₁ α * ε₂ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ε₁ 1 * ε₂ 1 = 1
    rw [h₁.one, h₂.one, one_mul]
  · intro α β ha hb hc hd
    show ε₁ (α * β) * ε₂ (α * β) = ε₁ α * ε₂ α * (ε₁ β * ε₂ β)
    rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    show ε₁ (star α) * ε₂ (star α) = star (ε₁ α * ε₂ α)
    rw [h₁.conj α ha hb, h₂.conj α ha hb, star_mul']
  · obtain ⟨M₁, hM₁, hp₁⟩ := h₁.periodic
    obtain ⟨M₂, hM₂, hp₂⟩ := h₂.periodic
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun u v k ↦ ?_⟩
    have e1 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₁ : ℤ) * (M₂ * k) := by
      push_cast
      ring
    have e2 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₂ : ℤ) * (M₁ * k) := by
      push_cast
      ring
    constructor
    · show ε₁ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ * ε₂ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).1, ← e1, e2, (hp₂ u v _).1]
    · show ε₁ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ * ε₂ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ =
        ε₁ ⟨u, v⟩ * ε₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).2, ← e1, e2, (hp₂ u v _).2]
  · intro p hp h3
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.inert p hp h3).1 h, zero_mul]
      · rw [(h₂.inert p hp h3).1 h, mul_zero]
    · intro hdvd
      show ε₁ (-(p : GaussianInt)) * ε₂ (-(p : GaussianInt)) = 1
      rw [(h₁.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_right h b)),
        (h₂.inert p hp h3).2 (fun h ↦ hdvd (Dvd.dvd.mul_left h a)), one_mul]
  · intro p hp h1 A B hA hB hAB
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hdvd
      show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ = 0
      rcases hpZ.dvd_or_dvd hdvd with h | h
      · rw [(h₁.split p hp h1 A B hA hB hAB).1 h, zero_mul]
      · rw [(h₂.split p hp h1 A B hA hB hAB).1 h, mul_zero]
    · intro hdvd
      obtain ⟨hu₁, hr₁⟩ := (h₁.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_right h b))
      obtain ⟨hu₂, hr₂⟩ := (h₂.split p hp h1 A B hA hB hAB).2
        (fun h ↦ hdvd (Dvd.dvd.mul_left h a))
      haveI : Fact p.Prime := ⟨hp⟩
      have hp5 : 5 ≤ p := cm2K_five_le p h1
      have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
        rw [← hAB]
        ring
      have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
      have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
      constructor
      · show ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩ * star (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩) = 1
        rw [star_mul']
        linear_combination (ε₂ ⟨A, B⟩ * star (ε₂ ⟨A, B⟩)) * hu₁ + hu₂
      · show ((((ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).re * A + (ε₁ ⟨A, B⟩ * ε₂ ⟨A, B⟩).im * B : ℤ) : ZMod p)) *
          ((a * b : ℤ) : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast at hr₁ hr₂ ⊢
        rw [mul_pow]
        apply mul_left_cancel₀ hA0
        linear_combination
          ((((ε₂ ⟨A, B⟩).re : ZMod p) * A + ((ε₂ ⟨A, B⟩).im : ZMod p) * B) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hr₁ + (A : ZMod p) * hr₂ -
          (((ε₁ ⟨A, B⟩).im : ZMod p) * ((ε₂ ⟨A, B⟩).im : ZMod p) * (a : ZMod p) ^ ((p - 1) / 4) *
            (b : ZMod p) ^ ((p - 1) / 4)) * hABp

/-! ### The character of `-1` -/

/-- The quartic Hecke character of `-1`: the sign `(-1) ^ (B / 2)` at `A + B i`. -/
def leadH_epsNegOne (α : GaussianInt) : GaussianInt := if α.im % 4 = 0 then 1 else -1

theorem leadH_good_neg_one : leadH_Good (-1) leadH_epsNegOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsNegOne
    rw [Zsqrtd.im_one]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_mul]
    rcases (by omega : α.im % 4 = 0 ∨ α.im % 4 = 2) with h | h <;>
      rcases (by omega : β.im % 4 = 0 ∨ β.im % 4 = 2) with k | k
    · rw [if_pos h, if_pos k, if_pos (by omega), one_mul]
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), one_mul]
    · rw [if_neg (by omega), if_pos k, if_neg (by omega), mul_one]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
  · intro α _ _
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_star]
    by_cases h : α.im % 4 = 0
    · rw [if_pos h, if_pos (by omega), star_one]
    · rw [if_neg h, if_neg (by omega), star_neg, star_one]
  · refine ⟨4, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsNegOne
    have h : (v + ((4 : ℕ) : ℤ) * k) % 4 = v % 4 := by
      push_cast
      omega
    simp only [h]
  · intro p hp _
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    unfold leadH_epsNegOne
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd (dvd_neg.mp h) (leadH_not_dvd_one hp), fun _ ↦ ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hpow : ((-1 : ℤ) : ZMod p) ^ ((p - 1) / 4) = ((OMATW.tw4REP_chi B : ℤ) : ZMod p) := by
      rw [Int.cast_neg, Int.cast_one, OMACM8.cm8CntA_neg_one_pow p h1,
        OMATW.tw4REP_chi8Z hAB hA hB]
    rw [hpow]
    unfold leadH_epsNegOne OMATW.tw4REP_chi
    show ((if B % 4 = 0 then (1 : GaussianInt) else -1) *
        star (if B % 4 = 0 then (1 : GaussianInt) else -1) = 1) ∧ _
    by_cases h : B % 4 = 0
    · simp only [if_pos h]
      refine ⟨by rw [star_one, one_mul], ?_⟩
      simp
    · simp only [if_neg h]
      refine ⟨by rw [star_neg, star_one]; norm_num, ?_⟩
      simp

/-! ### The character of `2` -/

/-- The quartic Hecke character of `2`: the unit `(-i) ^ (B / 2)` at `A + B i`. -/
def leadH_epsTwo (α : GaussianInt) : GaussianInt := cm2E_unit (-α.im)

theorem leadH_good_two : leadH_Good 2 leadH_epsTwo := by
  have hnd : ∀ p : ℕ, p.Prime → p % 4 = 1 ∨ p % 4 = 3 → ¬ (p : ℤ) ∣ 2 := by
    intro p hp hp4 h
    have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have h2 := Nat.le_of_dvd (by norm_num) h1
    have h3 := hp.two_le
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsTwo
    rw [Zsqrtd.im_one, neg_zero]
    rfl
  · intro α β ha hb hc hd
    have h8 := cm2E_mod_eight ha hb hc hd
    unfold leadH_epsTwo
    rw [← cm2E_unit_add (b := -α.im) (d := -β.im) (by omega) (by omega)]
    apply cm2E_unit_congr
    rw [Zsqrtd.im_mul]
    omega
  · intro α _ hb
    unfold leadH_epsTwo
    rw [Zsqrtd.im_star, ← cm2E_unit_neg (by omega)]
  · refine ⟨8, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadH_epsTwo
    apply cm2E_unit_congr
    show (-(v + ((8 : ℕ) : ℤ) * k)) % 8 = (-v) % 8
    push_cast
    omega
  · intro p hp h3
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inr h3)), fun _ ↦ ?_⟩
    unfold leadH_epsTwo
    rw [Zsqrtd.im_neg, Zsqrtd.im_natCast, neg_zero, neg_zero]
    rfl
  · intro p hp h1 A B hA hB hAB
    refine ⟨fun h ↦ absurd h (hnd p hp (Or.inl h1)), fun _ ↦ ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨cm2E_unit_mul_star _, ?_⟩
    have hp5 : 5 ≤ p := cm2K_five_le p h1
    have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
      rw [← hAB]
      ring
    have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
    have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
    obtain ⟨t0, t4, t2, t6⟩ := two_pow_quarter p A B hA hB hAB
    have hc : ((2 : ℤ) : ZMod p) = 2 := Int.cast_ofNat 2
    rw [hc]
    show ((((cm2E_unit (-B)).re * A + (cm2E_unit (-B)).im * B : ℤ) : ZMod p)) *
      (2 : ZMod p) ^ ((p - 1) / 4) = (A : ZMod p)
    unfold cm2E_unit
    rcases (by omega : B % 8 = 0 ∨ B % 8 = 4 ∨ B % 8 = 2 ∨ B % 8 = 6) with hb | hb | hb | hb
    · rw [if_pos (by omega), t0 hb]
      simp
    · rw [if_neg (by omega), if_pos (by omega), t4 hb]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [zero_mul, zero_add]
      push_cast
      apply mul_left_cancel₀ hA0
      linear_combination (-(B : ZMod p)) * t2 hb - hABp
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [zero_mul, zero_add, one_mul]
      apply mul_left_cancel₀ hA0
      linear_combination (B : ZMod p) * t6 hb - hABp

/-! ### Reduction to the odd primes -/

/-- If every odd prime `q` has a quartic Hecke character for `q` (if `q = 1 mod 4`) or for `-q`
(if `q = 3 mod 4`), then every nonzero integer has a quartic Hecke character. -/
theorem leadH_good_of_primes
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ ε, leadH_Good (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) ε)
    (a : ℤ) (ha : a ≠ 0) : ∃ ε, leadH_Good a ε := by
  have hprime : ∀ q : ℕ, q.Prime → ∃ ε, leadH_Good (q : ℤ) ε := by
    intro q hq
    by_cases hq2 : q = 2
    · subst hq2
      exact ⟨_, leadH_good_two⟩
    · obtain ⟨ε, hε⟩ := h q hq hq2
      by_cases h1 : q % 4 = 1
      · rw [if_pos h1] at hε
        exact ⟨ε, hε⟩
      · rw [if_neg h1] at hε
        have h2 := leadH_good_mul leadH_good_neg_one hε
        have e : (-1 : ℤ) * -(q : ℤ) = q := by ring
        rw [e] at h2
        exact ⟨_, h2⟩
  have hnat : ∀ n : ℕ, n ≠ 0 → ∃ ε, leadH_Good (n : ℤ) ε := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h0 ↦ absurd rfl h0
    | one => exact fun _ ↦ ⟨_, by exact_mod_cast leadH_good_one⟩
    | prime_mul p n hp ih =>
      intro hpn
      obtain ⟨ε₁, h₁⟩ := hprime p hp
      obtain ⟨ε₂, h₂⟩ := ih (fun h0 ↦ hpn (by rw [h0, mul_zero]))
      exact ⟨_, by exact_mod_cast leadH_good_mul h₁ h₂⟩
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨ε, hε⟩ := hnat a.natAbs (Int.natAbs_ne_zero.mpr ha)
    have h2 := leadH_good_mul leadH_good_neg_one hε
    have e : (-1 : ℤ) * (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
      ring
    rw [e] at h2
    exact ⟨_, h2⟩
  · obtain ⟨ε, hε⟩ := hnat a.natAbs (Int.natAbs_ne_zero.mpr ha)
    have e : (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [e] at hε
    exact ⟨ε, hε⟩

/-! ## Module LeadHE -/

/-!
Fourth roots of unity in a field with a square root of `-1`

Let `F` be a field in which `2 ≠ 0`, with an element `f` such that `f * f = -1`. The ring
homomorphism `leadH_hom f : ℤ[i] → F` sends `i` to `f`. The fourth roots of unity of `F` are
`1, -1, f, -f`, and `leadH_lift f : F → ℤ[i]` sends them to `1, -1, i, -i` (and every other
element to `0`): it is a section of `leadH_hom f` on `{0, 1, -1, f, -f}`, multiplicative there.
-/

/-- The ring homomorphism from the Gaussian integers that sends `i` to a square root `f` of
`-1`. -/
def leadH_hom {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) : GaussianInt →+* F :=
  Zsqrtd.lift ⟨f, by rw [hf]; simp⟩

lemma leadH_hom_apply {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z = z.re + z.im * f :=
  Zsqrtd.lift_apply_apply _ z

/-- The image of the conjugate is given by the homomorphism attached to `-f`. -/
lemma leadH_hom_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf (star z) = z.re - z.im * f := by
  rw [leadH_hom_apply, Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

/-- The image of an integer. -/
lemma leadH_hom_intCast {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (n : ℤ) :
    leadH_hom f hf (n : GaussianInt) = (n : F) :=
  map_intCast _ n

/-- The image of the norm. -/
lemma leadH_hom_mul_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1) (z : GaussianInt) :
    leadH_hom f hf z * leadH_hom f hf (star z) = ((z.norm : ℤ) : F) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, leadH_hom_intCast]

/-- The set `{0, 1, -1, f, -f}`. -/
def leadH_IsRoot {F : Type*} [Field F] (f : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = -1 ∨ t = f ∨ t = -f

lemma leadH_isRoot_zero {F : Type*} [Field F] (f : F) : leadH_IsRoot f 0 := Or.inl rfl

/-- A fourth root of unity is `1`, `-1`, `f` or `-f`. -/
lemma leadH_isRoot_of_pow_four {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t ^ 4 = 1) : leadH_IsRoot f t := by
  have h : (t - 1) * (t + 1) * (t - f) * (t + f) = 0 := by
    linear_combination ht - (t ^ 2 - 1) * hf
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))))

/-- An element that is zero or a fourth root of unity is in the set. -/
lemma leadH_isRoot_of {F : Type*} [Field F] {f : F} (hf : f * f = -1) {t : F}
    (ht : t = 0 ∨ t ^ 4 = 1) : leadH_IsRoot f t := by
  rcases ht with rfl | ht
  · exact leadH_isRoot_zero f
  · exact leadH_isRoot_of_pow_four hf ht

/-- The lift of the fourth roots of unity of `F` to the Gaussian integers. -/
noncomputable def leadH_lift {F : Type*} [Field F] (f : F) (t : F) : GaussianInt := by
  classical
  exact if t = 1 then 1 else if t = -1 then -1 else if t = f then ⟨0, 1⟩
    else if t = -f then ⟨0, -1⟩ else 0

section lift

variable {F : Type*} [Field F] {f : F}

lemma leadH_one_ne_neg_one (h2 : (2 : F) ≠ 0) : (1 : F) ≠ -1 := by
  intro h
  apply h2
  linear_combination h

lemma leadH_f_ne_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ 1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_neg_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -1 := by
  rintro rfl
  apply h2
  linear_combination hf

lemma leadH_f_ne_zero (hf : f * f = -1) : f ≠ 0 := by
  rintro rfl
  rw [mul_zero] at hf
  exact one_ne_zero (neg_eq_zero.mp hf.symm)

lemma leadH_f_ne_neg (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : f ≠ -f := by
  intro h
  have h3 : (2 : F) * f = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h2 h4
  · exact leadH_f_ne_zero hf h4

lemma leadH_lift_one : leadH_lift f 1 = 1 := by
  unfold leadH_lift
  rw [if_pos rfl]

lemma leadH_lift_neg_one (h2 : (2 : F) ≠ 0) : leadH_lift f (-1) = -1 := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_one_ne_neg_one h2 h.symm), if_pos rfl]

lemma leadH_lift_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f f = ⟨0, 1⟩ := by
  unfold leadH_lift
  rw [if_neg (leadH_f_ne_one hf h2), if_neg (leadH_f_ne_neg_one hf h2), if_pos rfl]

lemma leadH_lift_neg_f (hf : f * f = -1) (h2 : (2 : F) ≠ 0) : leadH_lift f (-f) = ⟨0, -1⟩ := by
  unfold leadH_lift
  rw [if_neg (fun h ↦ leadH_f_ne_neg_one hf h2 (neg_eq_iff_eq_neg.mp h)),
    if_neg (fun h ↦ leadH_f_ne_one hf h2 (neg_injective h)),
    if_neg (fun h ↦ leadH_f_ne_neg hf h2 h.symm), if_pos rfl]

lemma leadH_lift_zero (hf : f * f = -1) : leadH_lift f 0 = 0 := by
  unfold leadH_lift
  rw [if_neg zero_ne_one, if_neg (fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)),
    if_neg (fun h ↦ leadH_f_ne_zero hf h.symm),
    if_neg (fun h ↦ leadH_f_ne_zero hf (neg_eq_zero.mp h.symm))]

/-- The lift is multiplicative on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_lift_mul (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F} (hs : leadH_IsRoot f s)
    (ht : leadH_IsRoot f t) : leadH_lift f (s * t) = leadH_lift f s * leadH_lift f t := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero, hf,
      leadH_lift_zero hf, leadH_lift_one, leadH_lift_neg_one h2, leadH_lift_f hf h2,
      leadH_lift_neg_f hf h2] <;> decide

/-- The lift is a section of the homomorphism on the set `{0, 1, -1, f, -f}`. -/
lemma leadH_hom_lift (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : leadH_IsRoot f t) :
    leadH_hom f hf (leadH_lift f t) = t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [leadH_lift_zero hf, map_zero]
  · rw [leadH_lift_one, map_one]
  · rw [leadH_lift_neg_one h2, map_neg, map_one]
  · rw [leadH_lift_f hf h2, leadH_hom_apply]
    simp
  · rw [leadH_lift_neg_f hf h2, leadH_hom_apply]
    simp

/-- The values of the lift. -/
lemma leadH_lift_cases (f t : F) :
    leadH_lift f t = 0 ∨ leadH_lift f t = 1 ∨ leadH_lift f t = -1 ∨
      leadH_lift f t = ⟨0, 1⟩ ∨ leadH_lift f t = ⟨0, -1⟩ := by
  unfold leadH_lift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inl rfl

/-- The lift of a fourth root of unity is a unit of norm one. -/
lemma leadH_lift_mul_star (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {t : F} (ht : t ^ 4 = 1) :
    leadH_lift f t * star (leadH_lift f t) = 1 := by
  rcases leadH_isRoot_of_pow_four hf ht with rfl | rfl | rfl | rfl | rfl
  · rw [zero_pow (by norm_num)] at ht
    exact absurd ht zero_ne_one
  · rw [leadH_lift_one]
    decide
  · rw [leadH_lift_neg_one h2]
    decide
  · rw [leadH_lift_f hf h2]
    decide
  · rw [leadH_lift_neg_f hf h2]
    decide

/-- The lift of the image of a Gaussian integer that is zero or a unit. -/
lemma leadH_lift_hom (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    leadH_lift f (leadH_hom f hf u) = u := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · rw [map_zero, leadH_lift_zero hf]
  · rw [map_one, leadH_lift_one]
  · rw [map_neg, map_one, leadH_lift_neg_one h2]
  · have e : leadH_hom f hf ⟨0, 1⟩ = f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_f hf h2]
  · have e : leadH_hom f hf ⟨0, -1⟩ = -f := by
      rw [leadH_hom_apply]
      simp
    rw [e, leadH_lift_neg_f hf h2]

/-- If the product of two fourth roots of unity is `1`, their lifts are conjugate. -/
lemma leadH_lift_star_of_mul_eq_one (hf : f * f = -1) (h2 : (2 : F) ≠ 0) {s t : F}
    (hs : s ^ 4 = 1) (ht : t ^ 4 = 1) (hst : s * t = 1) :
    leadH_lift f s = star (leadH_lift f t) := by
  have h1 := leadH_lift_mul hf h2 (leadH_isRoot_of_pow_four hf hs)
    (leadH_isRoot_of_pow_four hf ht)
  rw [hst, leadH_lift_one] at h1
  have h3 := leadH_lift_mul_star hf h2 ht
  have h4 : leadH_lift f s = leadH_lift f s * (leadH_lift f t * star (leadH_lift f t)) := by
    rw [h3, mul_one]
  rw [h4, ← mul_assoc, ← h1, one_mul]

end lift

/-! ## Module LeadHF -/

/-!
The quartic residue character modulo a Gaussian prime and its Jacobi sum

Let `p` be a prime with `p % 4 = 1` and let `f` be a square root of `-1` in `ZMod p` (it
determines the Gaussian prime `π = A + B i` of norm `p` with `f * A = B`, that is the kernel of
`leadH_hom f : ℤ[i] → ZMod p`). The quartic residue character `leadH_chi p hp f hf` is the
multiplicative character of `ZMod p` with values in `ℤ[i]` such that `χ x ≡ x ^ ((p - 1) / 4)`
modulo `π` (`leadH_hom_chi`). Its Jacobi sum `J(χ, χ)` is `π` or `-π` (`leadH_jacobiSum`):
it is divisible by `π` (a sum of a polynomial of degree `< p - 1` over `ZMod p` vanishes), its
norm is `p`, and it is congruent to `-1` modulo `2`.
-/

/-- `x ^ ((p - 1) / 4)` is zero or a fourth root of unity. -/
lemma leadH_isRoot_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {f : ZMod p} (hf : f * f = -1)
    (x : ZMod p) : leadH_IsRoot f (x ^ ((p - 1) / 4)) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  apply leadH_isRoot_of hf
  by_cases hx : x = 0
  · left
    rw [hx, zero_pow (by omega)]
  · right
    rw [← pow_mul]
    have e : (p - 1) / 4 * 4 = p - 1 := by omega
    rw [e]
    exact ZMod.pow_card_sub_one_eq_one hx

/-- The quartic residue character modulo the Gaussian prime attached to a square root `f` of
`-1` in `ZMod p`. -/
noncomputable def leadH_chi (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p)
    (hf : f * f = -1) : MulChar (ZMod p) GaussianInt where
  toFun x := leadH_lift f (x ^ ((p - 1) / 4))
  map_one' := by
    rw [one_pow]
    exact leadH_lift_one
  map_mul' x y := by
    rw [mul_pow]
    exact leadH_lift_mul hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)
      (leadH_isRoot_pow p hp hf y)
  map_nonunit' x hx := by
    have hx0 : x = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hx
    have hp5 : 5 ≤ p := cm2K_five_le p hp
    show leadH_lift f (x ^ ((p - 1) / 4)) = 0
    rw [hx0, zero_pow (by omega), leadH_lift_zero hf]

section chi

variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

lemma leadH_chi_apply (x : ZMod p) :
    leadH_chi p hp f hf x = leadH_lift f (x ^ ((p - 1) / 4)) := rfl

/-- The character is the quartic residue symbol: its value at `x` is congruent to
`x ^ ((p - 1) / 4)`. -/
lemma leadH_hom_chi (x : ZMod p) :
    leadH_hom f hf (leadH_chi p hp f hf x) = x ^ ((p - 1) / 4) := by
  rw [leadH_chi_apply]
  exact leadH_hom_lift hf (cm2K_two_ne_zero p hp) (leadH_isRoot_pow p hp hf x)

/-- The values of the character. -/
lemma leadH_chi_cases (x : ZMod p) :
    leadH_chi p hp f hf x = 0 ∨ leadH_chi p hp f hf x = 1 ∨ leadH_chi p hp f hf x = -1 ∨
      leadH_chi p hp f hf x = ⟨0, 1⟩ ∨ leadH_chi p hp f hf x = ⟨0, -1⟩ :=
  leadH_lift_cases f _

/-- The value of the character at a nonzero element is a unit of norm one. -/
lemma leadH_chi_mul_star {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x * star (leadH_chi p hp f hf x) = 1 := by
  rw [leadH_chi_apply]
  apply leadH_lift_mul_star hf (cm2K_two_ne_zero p hp)
  rw [← pow_mul]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have e : (p - 1) / 4 * 4 = p - 1 := by omega
  rw [e]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The fourth power of a value of the character at a nonzero element is `1`. -/
lemma leadH_chi_pow_four_apply {x : ZMod p} (hx : x ≠ 0) :
    leadH_chi p hp f hf x ^ 4 = 1 := by
  have h := leadH_chi_mul_star p hp f hf hx
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h ⊢ <;>
    revert h <;> decide

/-- The cube of a value of the character is its conjugate. -/
lemma leadH_chi_pow_three_apply (x : ZMod p) :
    leadH_chi p hp f hf x ^ 3 = star (leadH_chi p hp f hf x) := by
  rcases leadH_chi_cases p hp f hf x with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

/-- The character has order dividing `4`. -/
lemma leadH_chi_pow_four : leadH_chi p hp f hf ^ 4 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact leadH_chi_pow_four_apply p hp f hf a.ne_zero

/-- The square of the character is not trivial. -/
lemma leadH_chi_sq_ne_one : leadH_chi p hp f hf ^ 2 ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  have h3 : (leadH_chi p hp f hf ^ 2) a = 1 := by
    rw [h]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
  rw [MulChar.pow_apply' _ two_ne_zero] at h3
  have h4 := congrArg (leadH_hom f hf) h3
  rw [map_pow, leadH_hom_chi, map_one, ← pow_mul] at h4
  have e : (p - 1) / 4 * 2 = p / 2 := by omega
  rw [e, h1] at h4
  apply h2
  linear_combination -h4

/-- There is a nonzero element at which the square of the character takes the value `-1`. -/
lemma leadH_chi_exists_sq_eq_neg_one :
    ∃ a : ZMod p, a ≠ 0 ∧ leadH_chi p hp f hf a ^ 2 = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cm2K_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p ha0).mpr h1) ha
    · exact h1
  refine ⟨a, ha0, ?_⟩
  have h4 : leadH_hom f hf (leadH_chi p hp f hf a ^ 2) = -1 := by
    rw [map_pow, leadH_hom_chi, ← pow_mul]
    have e : (p - 1) / 4 * 2 = p / 2 := by omega
    rw [e, h1]
  have h5 := leadH_chi_mul_star p hp f hf ha0
  rcases leadH_chi_cases p hp f hf a with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h4 h5 ⊢
  · exact absurd h5 (by decide)
  · exfalso
    rw [one_pow, map_one] at h4
    apply h2
    linear_combination h4
  · exfalso
    rw [neg_one_sq, map_one] at h4
    apply h2
    linear_combination h4
  · decide
  · decide

/-- The character is not trivial. -/
lemma leadH_chi_ne_one : leadH_chi p hp f hf ≠ 1 := by
  intro h
  apply leadH_chi_sq_ne_one p hp f hf
  rw [h, one_pow]

/-- The inverse of the character is its cube. -/
lemma leadH_chi_inv : (leadH_chi p hp f hf)⁻¹ = leadH_chi p hp f hf ^ 3 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact leadH_chi_pow_four p hp f hf

end chi

/-! ### The Jacobi sum -/

/-- The sum of `x ^ e * (1 - x) ^ e` over `ZMod p` vanishes if `2 * e < p - 1`. -/
lemma leadH_sum_pow_mul_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]
    omega), mul_zero]

/-- `i` is a primitive fourth root of unity in the Gaussian integers. -/
lemma leadH_isPrimitiveRoot_I : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl0 hl4
  interval_cases l <;> decide

section jacobi

variable (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (f : ZMod p) (hf : f * f = -1)

/-- The Jacobi sum is in the kernel of the reduction homomorphism. -/
lemma leadH_hom_jacobiSum :
    leadH_hom f hf (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = 0 := by
  rw [← jacobiSum_ringHomComp]
  unfold jacobiSum
  simp only [MulChar.ringHomComp_apply, leadH_hom_chi]
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  exact leadH_sum_pow_mul_pow p _ (by omega)

/-- The Jacobi sum of the inverse character is the conjugate of the Jacobi sum. -/
lemma leadH_jacobiSum_inv :
    jacobiSum (leadH_chi p hp f hf)⁻¹ (leadH_chi p hp f hf)⁻¹ =
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) := by
  rw [leadH_chi_inv]
  unfold jacobiSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.pow_apply' _ (by norm_num),
    leadH_chi_pow_three_apply, leadH_chi_pow_three_apply, star_mul']

/-- The norm of the Jacobi sum is `p`. -/
lemma leadH_jacobiSum_mul_star :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) *
      star (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)) = (p : GaussianInt) := by
  have hinj : Function.Injective GaussianInt.toComplex := fun x y h ↦
    GaussianInt.toComplex_inj.mp h
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]
    exact (Fact.out : p.Prime).ne_zero.symm
  have h1 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_ne_one p hp f hf)
  have h2 : (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex *
      (leadH_chi p hp f hf).ringHomComp GaussianInt.toComplex ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, ← pow_two]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadH_chi_sq_ne_one p hp f hf)
  have h3 := jacobiSum_mul_jacobiSum_inv hchar h1 h1 h2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
    ← map_mul, leadH_jacobiSum_inv] at h3
  apply hinj
  rw [h3, map_natCast]

/-- The Jacobi sum is congruent to `-1` modulo `2`. -/
lemma leadH_jacobiSum_parity :
    (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).re % 2 = 1 ∧
      (jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf)).im % 2 = 0 := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 4) (by norm_num)
    (leadH_chi_pow_four p hp f hf) (leadH_chi_pow_four p hp f hf)
    (by rw [ZMod.card]; omega) leadH_isPrimitiveRoot_I
  have e : ((⟨0, 1⟩ : GaussianInt) - 1) ^ 2 = ⟨0, -2⟩ := by decide
  rw [hz, e]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg,
    Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one]
  constructor <;> omega

end jacobi

/-- The kernel of the reduction homomorphism attached to `f` is generated by `A + B i`, where
`A ^ 2 + B ^ 2 = p` and `f * A = B`. -/
lemma leadH_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ}
    (hA : A % 2 = 1) (hAB : A ^ 2 + B ^ 2 = p) {f : ZMod p} (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {z : GaussianInt} (hz : leadH_hom f hf z = 0) :
    (⟨A, B⟩ : GaussianInt) ∣ z := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  rw [leadH_hom_apply] at hz
  have h1 : ((z.re * A + z.im * B : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (A : ZMod p) * hz - (z.im : ZMod p) * hfA
  have h2 : ((z.im * A - z.re * B : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hA0
    linear_combination (-(B : ZMod p)) * (A : ZMod p) * hz + (z.im : ZMod p) * hABp +
      (z.im : ZMod p) * (B : ZMod p) * hfA
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hπ0 : star (⟨A, B⟩ : GaussianInt) ≠ 0 := by
    intro h0
    have h3 := congrArg Zsqrtd.re h0
    rw [Zsqrtd.re_star, Zsqrtd.re_zero] at h3
    simp only at h3
    omega
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hπ0
  rw [Zsqrtd.ext_iff]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  constructor
  · linear_combination hc - c * hAB
  · linear_combination hd - d * hAB

/-- **The Jacobi sum of the quartic residue character** modulo `π = A + B i` (with `A` odd and
`B` even) is `π` or `-π`. -/
theorem leadH_jacobiSum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 2 = 1)
    (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = ⟨A, B⟩ ∨
      jacobiSum (leadH_chi p hp f hf) (leadH_chi p hp f hf) = -⟨A, B⟩ := by
  obtain ⟨w, hw⟩ := leadH_dvd_of_hom_eq_zero p hp hA hAB hf hfA (leadH_hom_jacobiSum p hp f hf)
  have hnorm := leadH_jacobiSum_mul_star p hp f hf
  obtain ⟨hre, him⟩ := leadH_jacobiSum_parity p hp f hf
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hp0 : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw1 : w * star w = 1 := by
    apply mul_left_cancel₀ hp0
    rw [hw, star_mul'] at hnorm
    rw [mul_one]
    nth_rewrite 1 [← hπ]
    linear_combination hnorm
  have hu : IsUnit w := (cm2E_norm_eq_one_iff w).mp (by
    have h := Zsqrtd.norm_eq_mul_conj w
    rw [hw1] at h
    exact_mod_cast h)
  rw [hw] at hre him ⊢
  rcases cm2E_unit_cases hu with rfl | rfl | rfl | rfl
  · left
    rw [mul_one]
  · right
    rw [mul_neg, mul_one]
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega
  · exfalso
    simp only [Zsqrtd.re_mul] at hre
    omega

/-! ## Module LeadHG -/

/-!
Quartic Gauss sums in characteristic `q`

Let `p ≠ q` be primes, `K` a field of characteristic `q`, `χ` a multiplicative character of
`ZMod p` with values in `K` such that `χ ^ 4 = 1` and `χ ^ 2 ≠ 1`, and `ψ` a primitive additive
character of `ZMod p` with values in `K`. Then, with `g` the Gauss sum and `J = J(χ, χ)`:

* `g ^ 4 = p * J ^ 2` (`leadH_gaussSum_pow_four`);
* `χ ^ q (q) * g ^ q = g(χ ^ q)` (`leadH_gaussSum_frob`, Frobenius);
* if `q % 4 = 1` then `χ q * (p * J ^ 2) ^ ((q - 1) / 4) = 1` (`leadH_gauss_one`);
* if `q % 4 = 3` then `(p * J ^ 2) ^ ((q + 1) / 4) = χ (-q) * p` (`leadH_gauss_three`).

For the quartic residue character modulo `π = A + B i` composed with a homomorphism
`θ : ℤ[i] → K`, the Jacobi sum is `± θ π`, so that `p * J ^ 2 = θ π ^ 3 * θ (star π)`:
this gives `leadH_recip_K`.
-/

section gauss

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

/-- The prime `p` is not zero in a field of characteristic `q ≠ p`. -/
lemma leadH_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The prime `q` is a unit in `ZMod p`. -/
lemma leadH_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- The fourth power of a quartic Gauss sum. -/
theorem leadH_gaussSum_pow_four (χ : MulChar (ZMod p) K) (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 4 = (p : K) * jacobiSum χ χ ^ 2 := by
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  have hq : (χ ^ 2).IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr (by
    rw [← pow_mul]
    exact hχ4)
  have h2 := gaussSum_sq hχ2 hq hψ
  have h3 : (χ ^ 2) (-1) = 1 := by
    rw [MulChar.pow_apply' _ two_ne_zero, ← map_pow, neg_one_sq, MulChar.map_one]
  rw [h3, one_mul, ZMod.card] at h2
  have h1' : gaussSum (χ ^ 2) ψ * jacobiSum χ χ = gaussSum χ ψ * gaussSum χ ψ := by
    rw [pow_two]
    exact h1
  linear_combination (-(gaussSum χ ψ ^ 2 + gaussSum (χ ^ 2) ψ * jacobiSum χ χ)) * h1' +
    jacobiSum χ χ ^ 2 * h2

/-- Frobenius acts on a Gauss sum. -/
theorem leadH_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := leadH_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

/-- The relation for a prime `q` with `q % 4 = 1`. -/
theorem leadH_gauss_one (hpq : p ≠ q) (hq : q % 4 = 1) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * ((p : K) * jacobiSum χ χ ^ 2) ^ ((q - 1) / 4) = 1 := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχq : χ ^ q = χ := by
    have e : q = 4 * (q / 4) + 1 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ4, one_pow, one_mul]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]
    exact leadH_natCast_ne_zero hpq) hχ1 hψ
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul]
  have e : 4 * ((q - 1) / 4) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e2] at hfrob
  linear_combination hfrob

/-- The relation for a prime `q` with `q % 4 = 3`. -/
theorem leadH_gauss_three (hpq : p ≠ q) (hq : q % 4 = 3) (χ : MulChar (ZMod p) K)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ ^ 2) ^ ((q + 1) / 4) = χ (-((q : ℕ) : ZMod p)) * (p : K) := by
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχ2
    rw [h, one_pow]
  have hχ3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ4
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 4 * (q / 4) + 3 := by omega
    calc χ ^ q = χ ^ (4 * (q / 4) + 3) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ4, one_pow, one_mul, hχ3]
  have hfrob := leadH_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg : χ⁻¹ (-1) = χ (-1) := by
    rw [MulChar.inv_apply', inv_neg_one]
  rw [hneg] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  have hmq : χ (-((q : ℕ) : ZMod p)) = χ (-1) * χ ((q : ℕ) : ZMod p) := by
    rw [← map_mul, neg_one_mul]
  rw [← leadH_gaussSum_pow_four χ hχ4 hχ2 ψ hψ, ← pow_mul, hmq]
  have e : 4 * ((q + 1) / 4) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination (-(gaussSum χ ψ ^ q * gaussSum χ ψ)) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob - χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv +
    χ ((q : ℕ) : ZMod p) * χ (-1) * hprod

end gauss

/-- **The Gauss sum relations for the quartic residue character.** Let `π = A + B i` be a
Gaussian prime of norm `p` (with `A` odd and `B` even), `χ` the quartic residue character
modulo `π`, `q ≠ p` an odd prime and `θ : ℤ[i] → K` a homomorphism to a field of characteristic
`q` that has a primitive additive character of `ZMod p`. Then
`θ (χ q) * (θ π ^ 3 * θ (star π)) ^ ((q - 1) / 4) = 1` if `q % 4 = 1`, and
`(θ π ^ 3 * θ (star π)) ^ ((q + 1) / 4) = θ (χ (-q)) * (θ π * θ (star π))` if `q % 4 = 3`. -/
theorem leadH_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 2 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p))
    {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    (q % 4 = 1 → leadH_hom I hI (leadH_chi p hp f hf ((q : ℕ) : ZMod p)) *
      (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q - 1) / 4) = 1) ∧
    (q % 4 = 3 → (leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩)) ^ ((q + 1) / 4) =
      leadH_hom I hI (leadH_chi p hp f hf (-((q : ℕ) : ZMod p))) *
        (leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩))) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K q 2] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')
  -- the character with values in `K`
  have hχ4 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 4 = 1 := by
    rw [MulChar.ringHomComp_pow, leadH_chi_pow_four, MulChar.ringHomComp_one]
  have hχ2 : (leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2 ≠ 1 := by
    intro h
    obtain ⟨a, ha0, ha⟩ := leadH_chi_exists_sq_eq_neg_one p hp f hf
    have h3 : ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI) ^ 2) a = 1 := by
      rw [h]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)
    rw [MulChar.pow_apply' _ two_ne_zero, MulChar.ringHomComp_apply, ← map_pow, ha, map_neg,
      map_one] at h3
    apply h2K
    linear_combination -h3
  -- the Jacobi sum
  have hJ : jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 = leadH_hom I hI ⟨A, B⟩ ^ 2 := by
    rw [jacobiSum_ringHomComp]
    rcases leadH_jacobiSum p hp hA hB hAB f hf hfA with h | h
    · rw [h]
    · rw [h, map_neg, neg_sq]
  have hπ : (⟨A, B⟩ : GaussianInt) * star (⟨A, B⟩ : GaussianInt) = (p : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    constructor
    · linear_combination hAB
    · ring
  have hpK : (p : K) = leadH_hom I hI ⟨A, B⟩ * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [← map_mul, hπ, map_natCast]
  have hpJ : (p : K) * jacobiSum ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI))
      ((leadH_chi p hp f hf).ringHomComp (leadH_hom I hI)) ^ 2 =
      leadH_hom I hI ⟨A, B⟩ ^ 3 * leadH_hom I hI (star ⟨A, B⟩) := by
    rw [hJ, hpK]
    ring
  constructor
  · intro hq
    have h := leadH_gauss_one hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply] at h
    exact h
  · intro hq
    have h := leadH_gauss_three hpq hq _ hχ4 hχ2 ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply, hpK] at h
    exact h

/-! ## Module LeadHH -/

/-!
The quartic symbol of a Gaussian integer modulo a rational prime `q`

Let `K` be a field of characteristic `q` (an odd prime) with a square root `I` of `-1`, and
`θ = leadH_hom I : ℤ[i] → K`. Frobenius acts on the image of `θ` as the identity if `q % 4 = 1`
and as conjugation if `q % 4 = 3` (`leadH_hom_pow_one`, `leadH_hom_pow_three`).

The element `leadH_Lam q I hI α` of `K` is
* `(θ α ^ 3 * θ (star α)) ^ ((q - 1) / 4)` if `q % 4 = 1`,
* `θ (star α) ^ ((q - 1) * ((q + 1) / 4))` if `q % 4 = 3` (the exponent is `(q² - 1) / 4`).

It is multiplicative in `α`, it only depends on `α` modulo `q`, it is zero or a fourth root of
unity, it is `1` at the rational integers prime to `q`, it vanishes exactly when `q` divides the
norm of `α`, and `Lam (star α) * Lam α = 1` otherwise.
-/

/-- The value in characteristic `q` of the quartic symbol modulo `q` of a Gaussian integer. -/
def leadH_Lam (q : ℕ) {K : Type*} [CommRing K] (I : K) (hI : I * I = -1) (α : GaussianInt) : K :=
  if q % 4 = 1 then (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) ^ ((q - 1) / 4)
  else leadH_hom I hI (star α) ^ ((q - 1) * ((q + 1) / 4))

/-- The exponent in the case `q % 4 = 3` is `(q² - 1) / 4`. -/
lemma leadH_exp_three {q : ℕ} (hq : q % 4 = 3) : (q - 1) * ((q + 1) / 4) * 4 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
  have e1 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
  have e2 : (4 * k + 3 + 1) / 4 = k + 1 := by omega
  rw [e1, e2]
  ring

/-- An odd prime is `1` or `3` modulo `4`. -/
lemma leadH_mod_four {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : q % 4 = 1 ∨ q % 4 = 3 := by
  rcases hq.eq_two_or_odd with h | h
  · exact absurd h hq2
  · omega

section basic

variable {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1)

include hI in
lemma leadH_I_pow_four : I ^ 4 = 1 := by
  linear_combination (I * I - 1) * hI

include hI in
lemma leadH_I_pow_one (hq : q % 4 = 1) : I ^ q = I := by
  have e : q = 4 * (q / 4) + 1 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 1) := by rw [← e]
    _ = I := by rw [pow_succ, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]

include hI in
lemma leadH_I_pow_three (hq : q % 4 = 3) : I ^ q = -I := by
  have e : q = 4 * (q / 4) + 3 := by omega
  calc I ^ q = I ^ (4 * (q / 4) + 3) := by rw [← e]
    _ = -I := by
      rw [pow_add, pow_mul, leadH_I_pow_four I hI, one_pow, one_mul]
      linear_combination I * hI

lemma leadH_Lam_mul (α β : GaussianInt) :
    leadH_Lam q I hI (α * β) = leadH_Lam q I hI α * leadH_Lam q I hI β := by
  unfold leadH_Lam
  split_ifs
  · rw [star_mul', map_mul, map_mul]
    ring
  · rw [star_mul', map_mul]
    ring

lemma leadH_Lam_one : leadH_Lam q I hI 1 = 1 := by
  unfold leadH_Lam
  split_ifs
  · rw [star_one, map_one, one_pow, one_mul, one_pow]
  · rw [star_one, map_one, one_pow]

/-- The symbol only depends on the images of the Gaussian integer and of its conjugate. -/
lemma leadH_Lam_congr {α β : GaussianInt} (h1 : leadH_hom I hI α = leadH_hom I hI β)
    (h2 : leadH_hom I hI (star α) = leadH_hom I hI (star β)) :
    leadH_Lam q I hI α = leadH_Lam q I hI β := by
  unfold leadH_Lam
  rw [h1, h2]

end basic

section qside

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

/-- Frobenius fixes the integers. -/
lemma leadH_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

/-- Fermat's little theorem in `K`. -/
lemma leadH_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := by
    intro h
    exact hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have h := leadH_intCast_pow (K := K) (q := q) n
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact h

/-- Frobenius on the image of the Gaussian integers. -/
lemma leadH_hom_pow (z : GaussianInt) :
    leadH_hom I hI z ^ q = (z.re : K) + (z.im : K) * I ^ q := by
  rw [leadH_hom_apply, add_pow_char, mul_pow, leadH_intCast_pow, leadH_intCast_pow]

/-- If `q % 4 = 1`, Frobenius is the identity on the image of the Gaussian integers. -/
lemma leadH_hom_pow_one (hq : q % 4 = 1) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI z := by
  rw [leadH_hom_pow, leadH_I_pow_one I hI hq, leadH_hom_apply]

/-- If `q % 4 = 3`, Frobenius is the conjugation on the image of the Gaussian integers. -/
lemma leadH_hom_pow_three (hq : q % 4 = 3) (z : GaussianInt) :
    leadH_hom I hI z ^ q = leadH_hom I hI (star z) := by
  rw [leadH_hom_pow, leadH_I_pow_three I hI hq, leadH_hom_star]
  ring

/-- If `q % 4 = 1`, a nonzero element of the image is a `(q - 1)`-th root of unity. -/
lemma leadH_hom_pow_sub_one (hq : q % 4 = 1) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact leadH_hom_pow_one I hI hq z

/-- If `q % 4 = 3`, a nonzero element of the image is a `(q² - 1)`-th root of unity. -/
lemma leadH_hom_pow_sq_sub_one (hq : q % 4 = 3) {z : GaussianInt} (hz : leadH_hom I hI z ≠ 0) :
    leadH_hom I hI z ^ ((q - 1) * ((q + 1) / 4) * 4) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, leadH_exp_three hq, pow_mul, leadH_hom_pow_three I hI hq,
    leadH_hom_pow_three I hI hq, star_star]

/-- The image of the norm. -/
lemma leadH_hom_mul_hom_star (z : GaussianInt) :
    leadH_hom I hI z * leadH_hom I hI (star z) = ((z.norm : ℤ) : K) :=
  leadH_hom_mul_star I hI z

/-! ### Properties of the symbol -/

omit [Fact (Nat.Prime q)] in
/-- The symbol is periodic of period `q`. -/
lemma leadH_Lam_periodic (u v k : ℤ) :
    leadH_Lam q I hI ⟨u + q * k, v⟩ = leadH_Lam q I hI ⟨u, v⟩ ∧
      leadH_Lam q I hI ⟨u, v + q * k⟩ = leadH_Lam q I hI ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring
  · apply leadH_Lam_congr
    · rw [leadH_hom_apply, leadH_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadH_hom_star, leadH_hom_star]
      push_cast
      rw [hq0]
      ring

/-- The symbol is `1` at a rational integer prime to `q`. -/
lemma leadH_Lam_intCast (hq2 : q ≠ 2) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadH_Lam q I hI (n : GaussianInt) = 1 := by
  have hs : star (n : GaussianInt) = (n : GaussianInt) := by
    rw [Zsqrtd.ext_iff]
    simp
  unfold leadH_Lam
  rw [hs, leadH_hom_intCast]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (3 + 1) * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, leadH_intCast_pow_sub_one hn, one_pow]

/-- The symbol is zero or a fourth root of unity. -/
lemma leadH_Lam_root (hq2 : q ≠ 2) (α : GaussianInt) :
    leadH_Lam q I hI α = 0 ∨ leadH_Lam q I hI α ^ 4 = 1 := by
  have hq5 := (Fact.out : q.Prime).two_le
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    by_cases hT : leadH_hom I hI α = 0
    · left
      rw [hT, zero_pow (by norm_num), zero_mul, zero_pow hm]
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', mul_zero, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 4 * 4 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 3 (q - 1), pow_mul, leadH_hom_pow_sub_one I hI hq hT,
      leadH_hom_pow_sub_one I hI hq hT', one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    by_cases hT' : leadH_hom I hI (star α) = 0
    · left
      rw [hT', zero_pow hm]
    right
    rw [← pow_mul]
    exact leadH_hom_pow_sq_sub_one I hI hq hT'

/-- The product of the symbols of a Gaussian integer and of its conjugate is `1` if `q` does
not divide the norm. -/
lemma leadH_Lam_star_mul (hq2 : q ≠ 2) {α : GaussianInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI (star α) * leadH_Lam q I hI α = 1 := by
  have hN := leadH_hom_mul_hom_star I hI α
  unfold leadH_Lam
  rw [star_star]
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : leadH_hom I hI (star α) ^ 3 * leadH_hom I hI α *
        (leadH_hom I hI α ^ 3 * leadH_hom I hI (star α)) =
        (leadH_hom I hI α * leadH_hom I hI (star α)) ^ 4 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 4 * ((q - 1) / 4) = q - 1 := by omega
    rw [e]
    exact leadH_intCast_pow_sub_one hα
  · have hq' : ¬ q % 4 = 1 := by omega
    simp only [if_neg hq']
    rw [← mul_pow, hN, pow_mul, leadH_intCast_pow_sub_one hα, one_pow]

/-- The symbol vanishes if `q` divides the norm. -/
lemma leadH_Lam_eq_zero (hq2 : q ≠ 2) {α : GaussianInt} (hα : (q : ℤ) ∣ α.norm) :
    leadH_Lam q I hI α = 0 := by
  have hq5 := (Fact.out : q.Prime).two_le
  have hN := leadH_hom_mul_hom_star I hI α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold leadH_Lam
  rcases leadH_mod_four (Fact.out : q.Prime) hq2 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 4 ≠ 0 := by omega
    have e : leadH_hom I hI α ^ 3 * leadH_hom I hI (star α) =
        leadH_hom I hI α ^ 2 * (leadH_hom I hI α * leadH_hom I hI (star α)) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 4) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 4 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    have hT' : leadH_hom I hI (star α) = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · rw [← leadH_hom_pow_three I hI hq, h, zero_pow (by omega)]
      · exact h
    rw [hT', zero_pow hm]

end qside

/-! ## Module LeadHI -/

/-!
Stages S3 and S4: the quartic reciprocity law for an odd rational prime

For an odd prime `q` let `q* = q` if `q % 4 = 1` and `q* = -q` if `q % 4 = 3`. The function
`leadH_epsQ q` on the Gaussian integers is the lift to `{0, 1, i, -1, -i}` of the symbol
`leadH_Lam q` computed in the algebraic closure of `ZMod q`. The reciprocity law
(`leadH_epsQ_eq`) says that at a Gaussian prime `π = A + B i` of norm `p ≠ q` it is the
conjugate of the quartic residue symbol of `q*` modulo `π`; hence `leadH_epsQ q` is the quartic
Hecke character of `q*` (`leadH_good_prime`).
-/

/-! ### From the Gauss sum relations to the symbol -/

section recip

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1)

omit [Fact (Nat.Prime q)] [CharP K q] in
/-- The case `q % 4 = 1`. -/
lemma leadH_star_eq_Lam_one (hq : q % 4 = 1) {u π : GaussianInt} (hu : u * star u = 1)
    (h : leadH_hom I hI u *
      (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) = 1) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  unfold leadH_Lam
  rw [if_pos hq]
  have h1 : leadH_hom I hI u * leadH_hom I hI (star u) = 1 := by
    rw [← map_mul, hu, map_one]
  linear_combination (-(leadH_hom I hI (star u))) * h +
    (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q - 1) / 4) * h1

/-- The case `q % 4 = 3`. -/
lemma leadH_star_eq_Lam_three (hq : q % 4 = 3) {u π : GaussianInt}
    (hπ : leadH_hom I hI π * leadH_hom I hI (star π) ≠ 0)
    (h : (leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4) =
      leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) :
    leadH_hom I hI (star u) = leadH_Lam q I hI π := by
  have hT : leadH_hom I hI (star π) ^ q = leadH_hom I hI π := by
    rw [leadH_hom_pow_three I hI hq, star_star]
  have hT2 : leadH_hom I hI π ^ q = leadH_hom I hI (star π) := leadH_hom_pow_three I hI hq π
  have hT'0 : leadH_hom I hI (star π) ≠ 0 := right_ne_zero_of_mul hπ
  -- apply Frobenius to the relation
  have h' : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q := by
    rw [h]
  have e_l : ((leadH_hom I hI π ^ 3 * leadH_hom I hI (star π)) ^ ((q + 1) / 4)) ^ q =
      ((leadH_hom I hI π ^ q) ^ 3 * leadH_hom I hI (star π) ^ q) ^ ((q + 1) / 4) := by ring
  have e_r : (leadH_hom I hI u * (leadH_hom I hI π * leadH_hom I hI (star π))) ^ q =
      leadH_hom I hI u ^ q * (leadH_hom I hI π ^ q * leadH_hom I hI (star π) ^ q) := by ring
  rw [e_l, e_r, hT2, hT, leadH_hom_pow_three I hI hq u] at h'
  -- express everything in terms of the image of the conjugate
  have e1 : leadH_hom I hI (star π) ^ 3 * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 3) := by
    rw [← hT, ← pow_add]
    congr 1
    omega
  have e2 : leadH_hom I hI (star π) * leadH_hom I hI π = leadH_hom I hI (star π) ^ (q + 1) := by
    rw [← hT, ← pow_succ']
  rw [e1, e2, ← pow_mul] at h'
  have hm : 4 * ((q + 1) / 4) = q + 1 := by omega
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  have hexp : (q + 3) * ((q + 1) / 4) = (q - 1) * ((q + 1) / 4) + (q + 1) := by
    have e3 : q + 3 = (q - 1) + 4 := by omega
    rw [e3, add_mul, hm]
  unfold leadH_Lam
  rw [if_neg (by omega)]
  apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT'0)
  rw [← pow_add, ← hexp]
  exact h'.symm

end recip

/-! ### The residue condition -/

/-- The conjugate of a unit or zero. -/
lemma leadH_star_cases {u : GaussianInt}
    (hu : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    star u = 0 ∨ star u = 1 ∨ star u = -1 ∨ star u = ⟨0, 1⟩ ∨ star u = ⟨0, -1⟩ := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))

/-- The square root of `-1` in `ZMod p` attached to `A + B i`. -/
lemma leadH_exists_f (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) :
    ∃ f : ZMod p, f * f = -1 ∧ f * (A : ZMod p) = (B : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hfA : (B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) = (B : ZMod p) := by
    rw [mul_assoc, inv_mul_cancel₀ hA0, mul_one]
  refine ⟨(B : ZMod p) * (A : ZMod p)⁻¹, ?_, hfA⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hA0)
  linear_combination ((B : ZMod p) * (A : ZMod p)⁻¹ * (A : ZMod p) + (B : ZMod p)) * hfA + hABp

/-- The conjugate of the quartic residue symbol of `x` modulo `A + B i` satisfies the residue
condition of a quartic Hecke character. -/
lemma leadH_residue (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) {A B : ℤ} (hA : A % 4 = 1)
    (hAB : A ^ 2 + B ^ 2 = p) (f : ZMod p) (hf : f * f = -1)
    (hfA : f * (A : ZMod p) = (B : ZMod p)) {x : ZMod p} (hx : x ≠ 0) :
    ((((star (leadH_chi p hp f hf x)).re * A + (star (leadH_chi p hp f hf x)).im * B : ℤ) :
      ZMod p)) * x ^ ((p - 1) / 4) = (A : ZMod p) := by
  have hp5 : 5 ≤ p := cm2K_five_le p hp
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hABp : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 = 0 := cm2K_sq_add_sq_eq_zero hAB
  have hu := leadH_chi_mul_star p hp f hf hx
  have hxy : (((leadH_chi p hp f hf x).re : ℤ) : ZMod p) ^ 2 +
      (((leadH_chi p hp f hf x).im : ℤ) : ZMod p) ^ 2 = 1 := by
    have h := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at h
    have h' := congrArg (fun z : ℤ ↦ (z : ZMod p)) h
    push_cast at h'
    linear_combination h'
  have h := leadH_hom_chi p hp f hf x
  rw [leadH_hom_apply] at h
  rw [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  apply mul_left_cancel₀ hA0
  linear_combination
    (-((A : ZMod p) * (((leadH_chi p hp f hf x).re : ZMod p) * A -
      ((leadH_chi p hp f hf x).im : ZMod p) * B))) * h +
    ((((leadH_chi p hp f hf x).re : ZMod p) * A - ((leadH_chi p hp f hf x).im : ZMod p) * B) *
      ((leadH_chi p hp f hf x).im : ZMod p)) * hfA +
    (A : ZMod p) ^ 2 * hxy - ((leadH_chi p hp f hf x).im : ZMod p) ^ 2 * hABp

/-! ### The field of characteristic `q` -/

/-- The algebraic closure of `ZMod q` has a square root of `-1`. -/
lemma leadH_exists_I (q : ℕ) [Fact q.Prime] : ∃ I : AlgebraicClosure (ZMod q), I * I = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod q)) (n := 2)
    (by norm_num)
  exact ⟨z, by rw [← pow_two]; exact hz⟩

/-- A square root of `-1` in the algebraic closure of `ZMod q`. -/
noncomputable def leadH_I (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (leadH_exists_I q)

lemma leadH_I_mul_self (q : ℕ) [Fact q.Prime] : leadH_I q * leadH_I q = -1 :=
  Classical.choose_spec (leadH_exists_I q)

/-- The algebraic closure of `ZMod q` has a primitive additive character of `ZMod p`, for a
prime `p ≠ q`. -/
lemma leadH_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  haveI : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

/-- `2` is not zero in the algebraic closure of `ZMod q` for an odd prime `q`. -/
lemma leadH_two_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (2 : AlgebraicClosure (ZMod q)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 2] at h'
  exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h')

/-! ### The quartic Hecke character of `q*` -/

/-- The quartic symbol modulo the odd prime `q`, with values in `{0, 1, i, -1, -i}`: the quartic
Hecke character of `q*`. -/
noncomputable def leadH_epsQ (q : ℕ) [Fact q.Prime] (α : GaussianInt) : GaussianInt :=
  leadH_lift (leadH_I q) (leadH_Lam q (leadH_I q) (leadH_I_mul_self q) α)

/-- **The quartic reciprocity law for an odd rational prime `q` and a Gaussian prime**
`π = A + B i` of norm `p ≠ q` (with `A ≡ 1` modulo `4` and `B` even): the symbol of `π` modulo
`q` is the conjugate of the quartic residue symbol modulo `π` of `q` (if `q % 4 = 1`) or of `-q`
(if `q % 4 = 3`). -/
theorem leadH_epsQ_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 1) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {A B : ℤ} (hA : A % 4 = 1) (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1) (hfA : f * (A : ZMod p) = (B : ZMod p)) :
    (q % 4 = 1 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf ((q : ℕ) : ZMod p))) ∧
    (q % 4 = 3 → leadH_epsQ q ⟨A, B⟩ = star (leadH_chi p hp f hf (-((q : ℕ) : ZMod p)))) := by
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  obtain ⟨ψ, hψ⟩ := leadH_exists_primitiveChar p q hpq
  have hrec := leadH_recip_K p q hp hq2 hpq (by omega : A % 2 = 1) hB hAB f hf hfA
    (leadH_I q) hI ψ hψ
  have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  constructor
  · intro hq4
    have hu := leadH_chi_mul_star p hp f hf hx0
    have hstar := leadH_star_eq_Lam_one (leadH_I q) hI hq4 hu (hrec.1 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))
  · intro hq4
    have hπ : leadH_hom (leadH_I q) hI ⟨A, B⟩ * leadH_hom (leadH_I q) hI (star ⟨A, B⟩) ≠ 0 := by
      rw [leadH_hom_mul_star]
      have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
        rw [Zsqrtd.norm_def]
        simp only
        linarith
      rw [hnorm, Int.cast_natCast]
      exact leadH_natCast_ne_zero hpq
    have hstar := leadH_star_eq_Lam_three (leadH_I q) hI hq4 hπ (hrec.2 hq4)
    unfold leadH_epsQ
    rw [← hstar]
    exact leadH_lift_hom hI h2 (leadH_star_cases (leadH_chi_cases p hp f hf _))

/-- **Stages S3 and S4.** The function `leadH_epsQ q` is the quartic Hecke character of `q` if
`q % 4 = 1`, and of `-q` if `q % 4 = 3`. -/
theorem leadH_good_prime (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    leadH_Good (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) (leadH_epsQ q) := by
  have hq : q.Prime := Fact.out
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  -- a prime divides `q*` if and only if it is `q`
  have hdvd : ∀ p : ℕ, p.Prime →
      ((p : ℤ) ∣ (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) ↔ p = q) := by
    intro p hp
    split_ifs
    · rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
    · rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hndvd : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro p hp hpq h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadH_epsQ
    rw [leadH_Lam_one, leadH_lift_one]
  · intro α β _ _ _ _
    unfold leadH_epsQ
    rw [leadH_Lam_mul]
    exact leadH_lift_mul hI h2 (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 α))
      (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 β))
  · intro α _ _
    unfold leadH_epsQ
    by_cases hα : (q : ℤ) ∣ α.norm
    · rw [leadH_Lam_eq_zero _ hI hq2 hα,
        leadH_Lam_eq_zero _ hI hq2 (α := star α) (by rwa [Zsqrtd.norm_conj]),
        leadH_lift_zero hI, star_zero]
    · have h1 := leadH_Lam_star_mul _ hI hq2 hα
      have ha : leadH_Lam q (leadH_I q) hI α ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 α).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1
          exact zero_ne_one h1)
      have hb : leadH_Lam q (leadH_I q) hI (star α) ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 (star α)).resolve_left (fun h0 ↦ by
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1)
      exact leadH_lift_star_of_mul_eq_one hI h2 hb ha h1
  · refine ⟨q, hq.pos, fun u v k ↦ ?_⟩
    unfold leadH_epsQ
    rw [(leadH_Lam_periodic _ hI u v k).1, (leadH_Lam_periodic _ hI u v k).2]
    exact ⟨rfl, rfl⟩
  · intro p hp _
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := -(p : GaussianInt)) (by
        rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, hpq]
        exact Dvd.intro _ rfl), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      have e : -(p : GaussianInt) = ((-(p : ℤ) : ℤ) : GaussianInt) := by
        push_cast
        rfl
      unfold leadH_epsQ
      rw [e, leadH_Lam_intCast _ hI hq2 (n := -(p : ℤ)) (by
        rw [dvd_neg]
        exact hndvd p hp hpq), leadH_lift_one]
  · intro p hp h1 A B hA hB hAB
    have hnorm : (⟨A, B⟩ : GaussianInt).norm = p := by
      rw [Zsqrtd.norm_def]
      simp only
      linarith
    constructor
    · intro hd
      have hpq : p = q := (hdvd p hp).mp hd
      unfold leadH_epsQ
      rw [leadH_Lam_eq_zero _ hI hq2 (α := ⟨A, B⟩) (by rw [hnorm, hpq]), leadH_lift_zero hI]
    · intro hd
      have hpq : p ≠ q := fun h ↦ hd ((hdvd p hp).mpr h)
      haveI : Fact p.Prime := ⟨hp⟩
      have hqN : ¬ (q : ℤ) ∣ (⟨A, B⟩ : GaussianInt).norm := by
        rw [hnorm]
        exact hndvd p hp hpq
      have h1' := leadH_Lam_star_mul _ hI hq2 hqN
      have hL4 : leadH_Lam q (leadH_I q) hI ⟨A, B⟩ ^ 4 = 1 :=
        (leadH_Lam_root _ hI hq2 _).resolve_left (fun h0 ↦ by
          rw [h0, mul_zero] at h1'
          exact zero_ne_one h1')
      refine ⟨leadH_lift_mul_star hI h2 hL4, ?_⟩
      obtain ⟨f, hf, hfA⟩ := leadH_exists_f p h1 hA hAB
      have hrec := leadH_epsQ_eq p q h1 hq2 hpq hA hB hAB f hf hfA
      have hx0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadH_isUnit_natCast (p := p) (q := q) hpq).ne_zero
      rcases leadH_mod_four hq hq2 with hq4 | hq4
      · rw [if_pos hq4, hrec.1 hq4, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA hx0
      · rw [if_neg (by omega), hrec.2 hq4, Int.cast_neg, Int.cast_natCast]
        exact leadH_residue p h1 hA hAB f hf hfA (neg_ne_zero.mpr hx0)

/-! ## Module LeadHJ -/

/-!
Stage S5: the Hasse-Weil conjecture for every elliptic curve `y² = x³ + a x`
-/

/-- Every nonzero integer has a quartic Hecke character. -/
theorem leadH_exists_good (a : ℤ) (ha : a ≠ 0) : ∃ ε, leadH_Good a ε :=
  leadH_good_of_primes (fun q hq hq2 ↦ by
    haveI : Fact q.Prime := ⟨hq⟩
    exact ⟨_, leadH_good_prime q hq2⟩) a ha

/-- The coefficients of the L-function of `y² = x³ + a x`, for an integer `a` that is not
divisible by a fourth power of a prime: they are the coefficients attached to a quartic Hecke
character of `a`, that is a sum over the Gaussian integers `α = u + v i` of norm `m` with
`u ≡ 1` modulo `4` and `v` even of the real parts of `ε α * α`. -/
theorem leadH_LFunction_j1728 (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a) :
    ∃ ε : GaussianInt → GaussianInt, leadH_Good a ε ∧ ∀ m : ℕ,
      (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction m = leadH_coeff ε m := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 2 Nat.prime_two (dvd_zero _)
  obtain ⟨ε, hε⟩ := leadH_exists_good a ha0
  exact ⟨ε, hε, leadH_LFunction_eq a ha hε⟩

/-- **The Hasse-Weil conjecture for every elliptic curve over `ℚ` with `j`-invariant `1728`**:
for an integer `a` that is not divisible by a fourth power of a prime, the L-function of
`y² = x³ + a x` has an entire continuation, of finite order at `s = 1`. -/
theorem hasseWeil_j1728 (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) L ∧
      meromorphicOrderAt L 1 = k := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 2 Nat.prime_two (dvd_zero _)
  obtain ⟨ε, hε⟩ := leadH_exists_good a ha0
  exact leadH_hasseWeil_of_good a ha hε

/-! ## Module LeadHK -/

/-!
Complements: the lattice form of the L-function and the classical reciprocity statement
-/

/-- The coefficients of the L-function of `y² = x³ + a x`, for an integer `a` that is not
divisible by a fourth power of a prime, are a lattice sum with periodic weights (in the sense of
`OMATW.latticeCoeff`, `OMATW.IsPeriodic2`). -/
theorem leadH_LFunction_eq_latticeCoeff (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a) :
    ∃ (M : ℕ) (φa φb : ℤ → ℤ → ℤ), 0 < M ∧ OMATW.IsPeriodic2 M φa ∧ OMATW.IsPeriodic2 M φb ∧
      ∀ m : ℕ, (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction m =
        OMATW.latticeCoeff φa φb m := by
  obtain ⟨ε, hε, hL⟩ := leadH_LFunction_j1728 a ha
  obtain ⟨M, hM, hper⟩ := hε.periodic
  refine ⟨4 * M, leadH_phiA ε, leadH_phiB ε, by omega, leadH_isPeriodic2_phiA hper,
    leadH_isPeriodic2_phiB hper, fun m ↦ ?_⟩
  rw [hL m, leadH_coeff_eq_latticeCoeff]

/-- The number of points of `y² = x³ + a x` modulo a prime `p = A² + B²` (with `A ≡ 1` modulo
`4` and `B` even) not dividing `a`, in terms of a quartic Hecke character `ε` of `a`. -/
theorem leadH_card_point {a : ℤ} {ε : GaussianInt → GaussianInt} (hε : leadH_Good a ε) (p : ℕ)
    [Fact p.Prime] (hp : p % 4 = 1) (hpa : ¬ (p : ℤ) ∣ a) {A B : ℤ} (hA : A % 4 = 1)
    (hB : B % 2 = 0) (hAB : A ^ 2 + B ^ 2 = p) :
    (Nat.card ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 - 2 * ((ε ⟨A, B⟩).re * A - (ε ⟨A, B⟩).im * B) := by
  have h := leadH_coeff_prime hε p (by omega) hpa
  rw [leadH_coeff_prime_one hε (Fact.out : p.Prime) hA hB hAB] at h
  linarith

/-! ### The symbol modulo `q` as a congruence in the Gaussian integers -/

/-- The values of the symbol modulo `q`. -/
lemma leadH_epsQ_cases (q : ℕ) [Fact q.Prime] (α : GaussianInt) :
    leadH_epsQ q α = 0 ∨ leadH_epsQ q α = 1 ∨ leadH_epsQ q α = -1 ∨
      leadH_epsQ q α = ⟨0, 1⟩ ∨ leadH_epsQ q α = ⟨0, -1⟩ :=
  leadH_lift_cases _ _

/-- The symbol modulo `q` is compatible with conjugation. -/
lemma leadH_epsQ_star (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (α : GaussianInt) :
    leadH_epsQ q (star α) = star (leadH_epsQ q α) := by
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  unfold leadH_epsQ
  by_cases hα : (q : ℤ) ∣ α.norm
  · rw [leadH_Lam_eq_zero _ hI hq2 hα,
      leadH_Lam_eq_zero _ hI hq2 (α := star α) (by rwa [Zsqrtd.norm_conj]),
      leadH_lift_zero hI, star_zero]
  · have h1 := leadH_Lam_star_mul _ hI hq2 hα
    have ha : leadH_Lam q (leadH_I q) hI α ^ 4 = 1 :=
      (leadH_Lam_root _ hI hq2 α).resolve_left (fun h0 ↦ by
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1)
    have hb : leadH_Lam q (leadH_I q) hI (star α) ^ 4 = 1 :=
      (leadH_Lam_root _ hI hq2 (star α)).resolve_left (fun h0 ↦ by
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1)
    exact leadH_lift_star_of_mul_eq_one hI h2 hb ha h1

/-- A Gaussian integer whose images in characteristic `q` under the two homomorphisms vanish is
divisible by `q`. -/
lemma leadH_natCast_dvd_of_hom (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {z : GaussianInt}
    (h1 : leadH_hom (leadH_I q) (leadH_I_mul_self q) z = 0)
    (h2 : leadH_hom (leadH_I q) (leadH_I_mul_self q) (star z) = 0) : (q : GaussianInt) ∣ z := by
  have hI := leadH_I_mul_self q
  have h2K := leadH_two_ne_zero q hq2
  rw [leadH_hom_apply] at h1
  rw [leadH_hom_star] at h2
  have hre : ((z.re : ℤ) : AlgebraicClosure (ZMod q)) = 0 := by
    apply mul_left_cancel₀ h2K
    linear_combination h1 + h2
  have him : ((z.im : ℤ) : AlgebraicClosure (ZMod q)) = 0 := by
    rw [hre, zero_add] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (leadH_f_ne_zero hI)
  rw [CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q] at hre him
  have h3 := (Zsqrtd.intCast_dvd (q : ℤ) z).mpr ⟨hre, him⟩
  rwa [Int.cast_natCast] at h3

/-- **The symbol modulo `q` as a congruence**: `leadH_epsQ q α` is the element of
`{0, 1, i, -1, -i}` that is congruent modulo `q`, in the ring of Gaussian integers, to
`(α ^ 3 * star α) ^ ((q - 1) / 4)` if `q % 4 = 1`, and to `(star α) ^ ((q ^ 2 - 1) / 4)` if
`q % 4 = 3`. -/
theorem leadH_epsQ_spec (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (α : GaussianInt) :
    (q % 4 = 1 → (q : GaussianInt) ∣ leadH_epsQ q α - (α ^ 3 * star α) ^ ((q - 1) / 4)) ∧
    (q % 4 = 3 → (q : GaussianInt) ∣ leadH_epsQ q α - (star α) ^ ((q - 1) * ((q + 1) / 4))) := by
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  -- the images of the symbol and of its conjugate
  have hε : ∀ β : GaussianInt, leadH_hom (leadH_I q) hI (leadH_epsQ q β) =
      leadH_Lam q (leadH_I q) hI β := fun β ↦
    leadH_hom_lift hI h2 (leadH_isRoot_of hI (leadH_Lam_root _ hI hq2 β))
  have hε' : leadH_hom (leadH_I q) hI (star (leadH_epsQ q α)) =
      leadH_Lam q (leadH_I q) hI (star α) := by
    rw [← leadH_epsQ_star q hq2, hε]
  constructor
  · intro hq4
    apply leadH_natCast_dvd_of_hom q hq2
    · rw [map_sub, hε, sub_eq_zero]
      unfold leadH_Lam
      rw [if_pos hq4, map_pow, map_mul, map_pow]
    · rw [star_sub, map_sub, hε', sub_eq_zero]
      unfold leadH_Lam
      rw [if_pos hq4, star_pow, star_mul', star_pow, star_star, map_pow, map_mul, map_pow]
  · intro hq4
    apply leadH_natCast_dvd_of_hom q hq2
    · rw [map_sub, hε, sub_eq_zero]
      unfold leadH_Lam
      rw [if_neg (by omega), map_pow]
    · rw [star_sub, map_sub, hε', sub_eq_zero]
      unfold leadH_Lam
      rw [if_neg (by omega), star_pow, star_star, map_pow]

/-- **The quartic reciprocity law for an odd rational prime `q` and a Gaussian prime**
`π = A + B i` of norm `p ≠ q`, with `A ≡ 1` modulo `4` and `B` even, as congruences in the ring
of Gaussian integers. Let `u` be a unit.
* If `q % 4 = 1` and `u ≡ (π ^ 3 * star π) ^ ((q - 1) / 4)` modulo `q`, then
  `u * q ^ ((p - 1) / 4) ≡ 1` modulo `π`.
* If `q % 4 = 3` and `u ≡ (star π) ^ ((q ^ 2 - 1) / 4)` modulo `q`, then
  `u * (-q) ^ ((p - 1) / 4) ≡ 1` modulo `π`.
(The exponent `(q ^ 2 - 1) / 4` is written `(q - 1) * ((q + 1) / 4)`.) -/
theorem leadH_quartic_reciprocity (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 1)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (A B : ℤ) (hA : A % 4 = 1) (hB : B % 2 = 0)
    (hAB : A ^ 2 + B ^ 2 = p) (u : GaussianInt) (hu : IsUnit u) :
    (q % 4 = 1 → (q : GaussianInt) ∣
        u - ((⟨A, B⟩ : GaussianInt) ^ 3 * star (⟨A, B⟩ : GaussianInt)) ^ ((q - 1) / 4) →
      (⟨A, B⟩ : GaussianInt) ∣ u * (q : GaussianInt) ^ ((p - 1) / 4) - 1) ∧
    (q % 4 = 3 → (q : GaussianInt) ∣
        u - (star (⟨A, B⟩ : GaussianInt)) ^ ((q - 1) * ((q + 1) / 4)) →
      (⟨A, B⟩ : GaussianInt) ∣ u * (-(q : GaussianInt)) ^ ((p - 1) / 4) - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hI := leadH_I_mul_self q
  have h2 := leadH_two_ne_zero q hq2
  have hp5 : 5 ≤ p := cm2K_five_le p hp4
  have hswap : B ^ 2 + A ^ 2 = (p : ℤ) := by
    rw [← hAB]
    ring
  have hA0 : (A : ZMod p) ≠ 0 := cm2K_intCast_ne_zero hp5 hswap (by omega)
  have hucases : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := Or.inr (cm2E_unit_cases hu)
  -- an element divisible by `q` has image zero in characteristic `q`
  have hker : ∀ z : GaussianInt, (q : GaussianInt) ∣ z → leadH_hom (leadH_I q) hI z = 0 := by
    rintro z ⟨c, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  obtain ⟨f, hf, hfA⟩ := leadH_exists_f p hp4 hA hAB
  -- the residue condition gives the divisibility by `π`
  have hfin : ∀ x : ℤ, ((u.re * A + u.im * B : ℤ) : ZMod p) * (x : ZMod p) ^ ((p - 1) / 4) =
      (A : ZMod p) → (⟨A, B⟩ : GaussianInt) ∣ u * (x : GaussianInt) ^ ((p - 1) / 4) - 1 := by
    intro x hx
    apply leadH_dvd_of_hom_eq_zero p hp4 (by omega : A % 2 = 1) hAB hf hfA
    rw [map_sub, map_mul, map_pow, map_one, leadH_hom_intCast, leadH_hom_apply]
    push_cast at hx
    apply mul_left_cancel₀ hA0
    linear_combination hx + (u.im : ZMod p) * (x : ZMod p) ^ ((p - 1) / 4) * hfA
  have hgood := leadH_good_prime q hq2
  have hndvd : ¬ (p : ℤ) ∣ (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) := by
    intro h
    split_ifs at h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h))
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp
        (dvd_neg.mp h)))
  obtain ⟨-, hres⟩ := (hgood.split p hp hp4 A B hA hB hAB).2 hndvd
  constructor
  · intro hq4 hdiv
    have h1 := hker _ hdiv
    rw [map_sub, sub_eq_zero] at h1
    have hε : leadH_epsQ q ⟨A, B⟩ = u := by
      unfold leadH_epsQ leadH_Lam
      rw [if_pos hq4, ← map_pow, ← map_mul, ← map_pow, ← h1]
      exact leadH_lift_hom hI h2 hucases
    rw [hε, if_pos hq4] at hres
    have h3 := hfin (q : ℤ) hres
    rw [Int.cast_natCast] at h3
    exact h3
  · intro hq4 hdiv
    have h1 := hker _ hdiv
    rw [map_sub, sub_eq_zero] at h1
    have hε : leadH_epsQ q ⟨A, B⟩ = u := by
      unfold leadH_epsQ leadH_Lam
      rw [if_neg (by omega), ← map_pow, ← h1]
      exact leadH_lift_hom hI h2 hucases
    rw [hε, if_neg (by omega)] at hres
    have h3 := hfin (-(q : ℤ)) hres
    rw [Int.cast_neg, Int.cast_natCast] at h3
    exact h3

/-! ## Module LeadHL -/

/-!
Curves isomorphic to `y² = x³ + b x`

The L-function of Mathlib is defined through a minimal equation at every prime, so it does not
depend on the Weierstrass equation. Here this is made explicit for the curves that are related by
a variable change `C` to an equation `y² = x³ + b x`, where the integer `b` is not divisible by
a fourth power of a prime: at the primes of bad reduction the local polynomial is `1`
(`leadH_localPolynomial_of_additive`, `leadH_localPolynomial_two`, from the lemmas of the
library on minimal equations, which allow a variable change), and at the other primes the
library gives the local factor from the point count of the model (`OMAAE.bridge`). Hence the
coefficients are those attached to a quartic Hecke character of `b`
(`leadH_LFunction_eq_of_variableChange`) and the L-function has an entire continuation
(`leadH_hasseWeil_of_variableChange`).
-/

section leadH_local

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

/-- The local polynomial at an odd prime `p` of an elliptic curve over the rationals that is
related by a variable change to `y² = x³ + b x`, where `b` is an integer that is divisible by
`p` and not by `p ^ 4`, is `1`: the reduction is additive. -/
theorem leadH_localPolynomial_of_additive (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (b : ℤ) (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpb : (p : ℤ) ∣ b) (hp4 : ¬ (p : ℤ) ^ 4 ∣ b) :
    (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
  have hπ : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((p : ℕ) : v.adicCompletionIntegers ℚ)} :=
    OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨p, hp⟩
  have h2 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣ 2 := by
    intro hd
    have hd' : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
        ((2 : ℤ) : v.adicCompletionIntegers ℚ) := by
      rwa [Int.cast_ofNat]
    have h3 : (p : ℤ) ∣ 2 := OMATW.tw4A1_dvd_of_intCast hp (OMATW.tw4A1_not_isUnit hπ) 2 hd'
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hπb : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
      ((b : ℤ) : v.adicCompletionIntegers ℚ) := by
    have hd := Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) _ _ hpb
    rwa [Int.cast_natCast] at hd
  have hπ4 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ^ 4 ∣
      ((b : ℤ) : v.adicCompletionIntegers ℚ) :=
    fun hd => hp4 (OMATW.tw4A1_pow_dvd_of_intCast hp hπ 4 b hd)
  obtain ⟨hmin, hΔ, hc₄⟩ := OMATW.tw4A1_isMinimal_of_uniformizer
    (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ) hπ h2
    (b : v.adicCompletionIntegers ℚ) hπb hπ4
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic)
  refine OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄
    (C.map (algebraMap ℚ (v.adicCompletion ℚ))) ?_
  rw [WeierstrassCurve.baseChange, map_variableChange, h]
  ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast]

/-- The local polynomial at `2` of an elliptic curve over the rationals that is related by a
variable change to `y² = x³ + b x`, where `b` is an integer that is not divisible by `16`,
is `1`: the reduction is additive. -/
theorem leadH_localPolynomial_two (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (b : ℤ) (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    (hb : ¬ (16 : ℤ) ∣ b) :
    (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have h2 : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) = Ideal.span {2} :=
    OMACME.maximalIdeal_two
  obtain ⟨W, hW⟩ : ∃ W : WeierstrassCurve ℤ, W = ⟨0, 0, 0, b, 0⟩ := ⟨_, rfl⟩
  have hΔ₀ : W.Δ = -64 * b ^ 3 := by
    rw [hW]
    exact OMATW.tw4A2_Δ b
  have hc₀ : W.c₄ = -48 * b := by
    rw [hW]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : (2 : ℤ) ∣ W.Δ := by
    rw [hΔ₀]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hc₄ : (2 : ℤ) ∣ W.c₄ := by
    rw [hc₀]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄) := by
    rw [hΔ₀, hc₀]
    by_cases hb2 : (2 : ℤ) ∣ b
    · right
      constructor <;> omega
    · left
      intro h12
      have h3 : (2 : ℤ) ∣ b ^ 3 := by
        generalize b ^ 3 = c at h12
        omega
      exact hb2 (Int.prime_two.dvd_of_dvd_pow h3)
  have hΔ₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ =
      ((W.Δ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
  have hc₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ =
      ((W.c₄ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₄, eq_intCast]
  have hmin' : IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
    rcases hmin with hmin | ⟨h5, h8⟩
    · refine OMACM8.cm8P2b_isMinimal_of_Δ h2 _ ?_
      rwa [hΔ₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
    · refine OMACM8.cm8P2b_isMinimal_of_c₄ h2 _ ?_ ?_
      · rwa [hc₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
      · rwa [hc₁, OMACM8.cm8P2b_two_pow_dvd_intCast_iff h2]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic)
  refine OMACME.localPolynomial_eq_one_of_isMinimal (E.baseChange (v.adicCompletion ℚ))
    ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) ?_ ?_
    (C.map (algebraMap ℚ (v.adicCompletion ℚ))) ?_
  · rw [map_Δ]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)
    rw [h2, Ideal.mem_span_singleton, hΔ₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.Δ hΔ
  · rw [map_c₄]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)
    rw [h2, Ideal.mem_span_singleton, hc₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.c₄ hc₄
  · rw [WeierstrassCurve.baseChange, map_variableChange, h, ← OMATW.tw4A2_map_eq, ← hW,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _

end leadH_local

/-- The coefficients at the powers of a prime vanish when the local polynomial is `1`. -/
lemma leadH_LFunction_prime_pow_of_localPolynomial (E : WeierstrassCurve ℚ) (p : ℕ)
    (hp : p.Prime)
    (h : (E.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)).adicCompletion
          ℚ)).localPolynomial
            ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
              IsDedekindDomain.HeightOneSpectrum
                (NumberField.RingOfIntegers ℚ)).adicCompletionIntegers ℚ) = 1) (j : ℕ) :
    E.LFunction (p ^ (j + 1)) = 0 := by
  have h' := OMACM2.cm2F_LFunction_prime_pow E ⟨p, hp⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h'
  rw [h, Polynomial.coe_one, hps] at h'
  rw [h', PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

/-- The coefficients of the L-function of an elliptic curve over the rationals that is related
by a variable change to `y² = x³ + b x`, where the integer `b` is not divisible by a fourth
power of a prime, are the coefficients attached to a quartic Hecke character of `b`. -/
theorem leadH_LFunction_eq_of_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange ℚ) (b : ℤ) (hb : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b)
    (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ))
    {ε : GaussianInt → GaussianInt} (hε : leadH_Good b ε) (m : ℕ) :
    E.LFunction m = leadH_coeff ε m := by
  have h16 : ¬ (16 : ℤ) ∣ b := by
    intro hd
    exact hb 2 Nat.prime_two (by norm_num; exact hd)
  have hmult := OMAHecke.isMultiplicative_LFunction E
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨leadH_coeff ε, leadH_coeff_zero ε⟩ : ArithmeticFunction ℤ) :=
    ⟨leadH_coeff_one hε, fun {m₁ m₂} h ↦ leadH_coeff_mul hε h⟩
  have key : (E.LFunction : ArithmeticFunction ℤ) = ⟨leadH_coeff ε, leadH_coeff_zero ε⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show E.LFunction (p ^ i) = leadH_coeff ε (p ^ i)
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hp2 : p = 2
    · -- the prime `2`
      subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
      · rw [leadH_coeff_two_pow]
        exact leadH_LFunction_prime_pow_of_localPolynomial E 2 Nat.prime_two
          (leadH_localPolynomial_two E C b h h16) j
    · by_cases hpb : (p : ℤ) ∣ b
      · -- an odd prime dividing `b`: additive reduction
        rcases i with _ | j
        · rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        · rw [leadH_coeff_prime_pow_of_dvd hε hpp hp2 hpb j]
          exact leadH_LFunction_prime_pow_of_localPolynomial E p hpp
            (leadH_localPolynomial_of_additive E C b h p hpp hp2 hpb (hb p hpp)) j
      · -- an odd prime not dividing `b`: good reduction
        have hΔ : ¬ (p : ℤ) ∣ (⟨0, 0, 0, b, 0⟩ : WeierstrassCurve ℤ).Δ := by
          rw [OMATW.tw4A2_Δ]
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
          intro hd
          rcases hpZ.dvd_or_dvd hd with hd | hd
          · exact OMACM8.not_dvd_two_pow hpp hp2 (d := -64) 6 (Or.inr (by norm_num)) hd
          · exact hpb (hpZ.dvd_of_dvd_pow hd)
        have hbr := OMAAE.bridge E ⟨0, 0, 0, b, 0⟩ C (by rw [h, OMATW.tw4A2_map_eq]) p hpp hΔ
        have h1 : E.LFunction p = leadH_coeff ε p := by
          rw [hbr.1, leadH_coeff_prime hε p hp2 hpb]
        induction i using Nat.twoStepInduction with
        | zero => rw [pow_zero, hmult.map_one, leadH_coeff_one hε]
        | one => rw [pow_one, h1]
        | more j ih0 ih1 =>
          rw [hbr.2 j, leadH_coeff_prime_pow hε hpp hp2 hpb j, ih0, ih1, h1]
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f m) key

/-- The L-function of an elliptic curve over the rationals that is related by a variable change
to `y² = x³ + b x`, where the integer `b` is not divisible by a fourth power of a prime, has an
entire continuation, of finite order at `s = 1`. -/
theorem leadH_hasseWeil_of_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : WeierstrassCurve.VariableChange ℚ) (b : ℤ) (hb : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b)
    (h : C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ)) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = k := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb 2 Nat.prime_two (dvd_zero _)
  obtain ⟨ε, hε⟩ := leadH_exists_good b hb0
  obtain ⟨L, k, hLd, hL, hk⟩ := leadH_hasseWeil_of_good b hb hε
  have hfun : E.LFunction = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction := by
    ext m
    rw [leadH_LFunction_eq_of_variableChange E C b hb h hε m, leadH_LFunction_eq b hb hε m]
  refine ⟨L, k, hLd, ⟨hL.1, fun s hs ↦ ?_⟩, hk⟩
  rw [hL.2 s hs]
  unfold WeierstrassCurve.LSeries
  rw [hfun]

/-! ## Module LeadHM -/

/-!
Every elliptic curve over the rationals with `j`-invariant `1728`

* `leadH_exists_fourth_power_free`, `leadH_exists_unit_rat`: every nonzero rational number `a`
  is `u ^ 4 * b` for a nonzero rational number `u` and an integer `b` that is not divisible by a
  fourth power of a prime;
* `leadH_hasseWeil_j1728_rat`: the Hasse-Weil conjecture for `y² = x³ + a x`, for every nonzero
  rational number `a`;
* `leadH_hasseWeil_of_j_eq_1728`: the Hasse-Weil conjecture for every elliptic curve over the
  rationals whose `j`-invariant is `1728` (such a curve has a short Weierstrass equation
  `y² = x³ + a₄ x + a₆`, and `j = 1728` forces `a₆ = 0`).
-/

/-- Every nonzero integer is `b * e ^ 4` with `b` not divisible by a fourth power of a prime. -/
lemma leadH_exists_fourth_power_free : ∀ (n : ℕ) (N : ℤ), N.natAbs = n → N ≠ 0 →
    ∃ (b : ℤ) (e : ℕ), 0 < e ∧ N = b * (e : ℤ) ^ 4 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN
    by_cases hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ N
    · exact ⟨N, 1, one_pos, by simp, hfree⟩
    · push Not at hfree
      obtain ⟨p, hp, N', rfl⟩ := hfree
      have hN' : N' ≠ 0 := right_ne_zero_of_mul hN
      have hlt : N'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have h1 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
        have h2 : 0 < N'.natAbs := Int.natAbs_pos.mpr hN'
        nlinarith
      obtain ⟨b, e, he, hbe, hb⟩ := ih N'.natAbs hlt N' rfl hN'
      refine ⟨b, p * e, Nat.mul_pos hp.pos he, ?_, hb⟩
      rw [hbe]
      push_cast
      ring

/-- Every nonzero rational number `a` is `u ^ 4 * b` with `u` a nonzero rational number and `b`
an integer that is not divisible by a fourth power of a prime. -/
lemma leadH_exists_unit_rat (a : ℚ) (ha : a ≠ 0) :
    ∃ (u : ℚˣ) (b : ℤ), (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b) ∧
      ((u⁻¹ : ℚˣ) : ℚ) ^ 4 * a = (b : ℚ) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
  have hden : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  obtain ⟨b, e, he, hbe, hb⟩ := leadH_exists_fourth_power_free _ (a.num * (a.den : ℤ) ^ 3) rfl
    (mul_ne_zero hnum (pow_ne_zero 3 hden))
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hd0 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  refine ⟨Units.mk0 ((e : ℚ) / (a.den : ℚ)) (div_ne_zero he0 hd0), b, hb, ?_⟩
  have ha' : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have hbe' : (a.num : ℚ) * (a.den : ℚ) ^ 3 = (b : ℚ) * (e : ℚ) ^ 4 := by exact_mod_cast hbe
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_pow, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero 4 he0)]
  linear_combination (a.den : ℚ) ^ 3 * ha' + hbe'

/-- The curve `y² = x³ + a x` over the rationals is elliptic for `a ≠ 0`. -/
lemma leadH_isElliptic_rat (a : ℚ) (ha : a ≠ 0) :
    (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  have hΔ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [WeierstrassCurve.isElliptic_iff, hΔ, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)

/-- The `j`-invariant of the curve `y² = x³ + a x` is `1728`. -/
lemma leadH_j_eq_1728 (a : ℚ) (ha : a ≠ 0) :
    @WeierstrassCurve.j ℚ _ (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ) (leadH_isElliptic_rat a ha) =
      1728 := by
  haveI := leadH_isElliptic_rat a ha
  haveI : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).IsShortNF := ⟨rfl, rfl, rfl⟩
  rw [WeierstrassCurve.j_of_isShortNF]
  show 6912 * a ^ 3 / (4 * a ^ 3 + 27 * (0 : ℚ) ^ 2) = 1728
  have h3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  rw [div_eq_iff (by
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    exact mul_ne_zero (by norm_num) h3)]
  ring

/-- **The Hasse-Weil conjecture for the curve `y² = x³ + a x`, for every nonzero rational
number `a`.** -/
theorem leadH_hasseWeil_j1728_rat (a : ℚ) (ha : a ≠ 0) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve.Affine ℚ) L ∧
      meromorphicOrderAt L 1 = k := by
  obtain ⟨u, b, hb, hub⟩ := leadH_exists_unit_rat a ha
  haveI := leadH_isElliptic_rat a ha
  refine leadH_hasseWeil_of_variableChange (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ)
    ⟨u, 0, 0, 0⟩ b hb ?_
  ext
  · show ((u⁻¹ : ℚˣ) : ℚ) * (0 + 2 * 0) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 2 * (0 - 0 * 0 + 3 * 0 - 0 ^ 2) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 3 * (0 + 0 * 0 + 2 * 0) = 0
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 4 * (a - 0 * 0 + 2 * 0 * 0 - (0 + 0 * 0) * 0 + 3 * 0 ^ 2 - 2 * 0 * 0) =
      (b : ℚ)
    rw [← hub]
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 6 * (0 + 0 * a + 0 ^ 2 * 0 + 0 ^ 3 - 0 * 0 - 0 ^ 2 - 0 * 0 * 0) = 0
    ring

/-- An elliptic curve over the rationals with `j`-invariant `1728` is related by a variable
change to an equation `y² = x³ + b x`, where `b` is an integer that is not divisible by a fourth
power of a prime. -/
theorem leadH_exists_variableChange_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = 1728) :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (b : ℤ), (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b) ∧
      C • E = (⟨0, 0, 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  haveI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  haveI : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨C₁, hC₁⟩ := E.exists_variableChange_isShortNF
  haveI := hC₁
  -- the short equation `y² = x³ + a₄ x + a₆` has `a₆ = 0`
  have hj₁ : (C₁ • E).j = 1728 := by
    rw [WeierstrassCurve.variableChange_j, hj]
  have hΔ₁ : (C₁ • E).Δ ≠ 0 := (C₁ • E).isUnit_Δ.ne_zero
  rw [WeierstrassCurve.Δ_of_isShortNF] at hΔ₁
  have hden : 4 * (C₁ • E).a₄ ^ 3 + 27 * (C₁ • E).a₆ ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ₁
  rw [WeierstrassCurve.j_of_isShortNF, div_eq_iff hden] at hj₁
  have ha₆ : (C₁ • E).a₆ = 0 := by
    have h2 : (C₁ • E).a₆ ^ 2 = 0 := by
      linear_combination (-1 / 46656 : ℚ) * hj₁
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have ha₄ : (C₁ • E).a₄ ≠ 0 := by
    intro h0
    apply hden
    rw [h0, ha₆]
    ring
  obtain ⟨u, b, hb, hub⟩ := leadH_exists_unit_rat _ ha₄
  refine ⟨⟨u, 0, 0, 0⟩ * C₁, b, hb, ?_⟩
  rw [mul_smul]
  ext
  · show ((u⁻¹ : ℚˣ) : ℚ) * ((C₁ • E).a₁ + 2 * 0) = 0
    rw [WeierstrassCurve.a₁_of_isShortNF]
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 2 * ((C₁ • E).a₂ - 0 * (C₁ • E).a₁ + 3 * 0 - 0 ^ 2) = 0
    rw [WeierstrassCurve.a₂_of_isShortNF]
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 3 * ((C₁ • E).a₃ + 0 * (C₁ • E).a₁ + 2 * 0) = 0
    rw [WeierstrassCurve.a₃_of_isShortNF]
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 4 * ((C₁ • E).a₄ - 0 * (C₁ • E).a₃ + 2 * 0 * (C₁ • E).a₂ -
      (0 + 0 * 0) * (C₁ • E).a₁ + 3 * 0 ^ 2 - 2 * 0 * 0) = (b : ℚ)
    rw [← hub]
    ring
  · show ((u⁻¹ : ℚˣ) : ℚ) ^ 6 * ((C₁ • E).a₆ + 0 * (C₁ • E).a₄ + 0 ^ 2 * (C₁ • E).a₂ + 0 ^ 3 -
      0 * (C₁ • E).a₃ - 0 ^ 2 - 0 * 0 * (C₁ • E).a₁) = 0
    rw [ha₆]
    ring

/-- **The Hasse-Weil conjecture for every elliptic curve over the rationals with `j`-invariant
`1728`**: its L-function has an entire continuation, of finite order at `s = 1`. -/
theorem leadH_hasseWeil_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = 1728) :
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = k := by
  obtain ⟨C, b, hb, h⟩ := leadH_exists_variableChange_of_j_eq_1728 E hj
  exact leadH_hasseWeil_of_variableChange E C b hb h

/-- The same statement in the form of the catalogue (`HasseWeil.exists_hasAnalyticContinuation_rat`
restricted to the curves with `j`-invariant `1728`): the L-series has an analytic continuation
to the complex plane. -/
theorem leadH_exists_hasAnalyticContinuation_of_j_eq_1728 (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hj : E.j = 1728) : ∃ L, HasseWeil.HasAnalyticContinuation E L := by
  obtain ⟨L, k, hLd, hL, -⟩ := leadH_hasseWeil_of_j_eq_1728 E hj
  exact ⟨L, fun z ↦ hLd.analyticAt z, hL.2⟩

/-- The coefficients of the L-function of an elliptic curve over the rationals with
`j`-invariant `1728`: they are attached to a quartic Hecke character of an integer `b` that is
not divisible by a fourth power of a prime, and they are a lattice sum with periodic weights. -/
theorem leadH_LFunction_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = 1728) :
    ∃ (b : ℤ) (ε : GaussianInt → GaussianInt), (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b) ∧
      leadH_Good b ε ∧ (∀ m : ℕ, E.LFunction m = leadH_coeff ε m) ∧
      ∃ (M : ℕ) (φa φb : ℤ → ℤ → ℤ), 0 < M ∧ OMATW.IsPeriodic2 M φa ∧ OMATW.IsPeriodic2 M φb ∧
        ∀ m : ℕ, E.LFunction m = OMATW.latticeCoeff φa φb m := by
  obtain ⟨C, b, hb, h⟩ := leadH_exists_variableChange_of_j_eq_1728 E hj
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb 2 Nat.prime_two (dvd_zero _)
  obtain ⟨ε, hε⟩ := leadH_exists_good b hb0
  have hL := leadH_LFunction_eq_of_variableChange E C b hb h hε
  obtain ⟨M, hM, hper⟩ := hε.periodic
  refine ⟨b, ε, hb, hε, hL, 4 * M, leadH_phiA ε, leadH_phiB ε, by omega,
    leadH_isPeriodic2_phiA hper, leadH_isPeriodic2_phiB hper, fun m ↦ ?_⟩
  rw [hL m, leadH_coeff_eq_latticeCoeff]

/-- The L-series of an elliptic curve over the rationals with `j`-invariant `1728` converges
absolutely on the half plane `Re s > 3 / 2`. -/
theorem leadH_lseriesSummable_of_j_eq_1728 (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = 1728) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ ((E.LFunction m : ℤ) : ℂ)) s := by
  obtain ⟨b, ε, -, -, -, M, φa, φb, hM, hpa, hpb, hL⟩ := leadH_LFunction_of_j_eq_1728 E hj
  have hfun : (fun m : ℕ ↦ ((E.LFunction m : ℤ) : ℂ)) =
      fun m : ℕ ↦ ((OMATW.latticeCoeff φa φb m : ℤ) : ℂ) := by
    funext m
    rw [hL m]
  rw [hfun]
  exact OMATW.lseriesSummable_latticeCoeff M hM φa φb hpa hpb hs

/-! ## Module LeadHN -/

/-!
An explicit quartic Hecke character for every nonzero integer

The quartic Hecke character of a nonzero integer `a` is the product of the characters of its
prime factors and of its sign:
* `leadH_epsPrime q`: the character of the prime number `q`, that is `leadH_epsTwo` for `q = 2`,
  `leadH_epsQ q` for `q ≡ 1 (mod 4)`, and `leadH_epsNegOne * leadH_epsQ q` for `q ≡ 3 (mod 4)`
  (as `q = (-1) * (-q)`);
* `leadH_epsNat n`: the product over the prime factorisation of the natural number `n`;
* `leadH_eps a`: the character `leadH_epsNat a.natAbs`, multiplied by `leadH_epsNegOne` if
  `a < 0`.

It is a quartic Hecke character of `a` (`leadH_good_eps`), periodic of period `8 * |a|`
(`leadH_eps_periodic`). Hence the coefficients of the L-function of `y² = x³ + a x` are an
explicit lattice sum (`leadH_LFunction_j1728_explicit`,
`leadH_LFunction_eq_latticeCoeff_explicit`).
-/

/-- The quartic Hecke character of a prime number `q`. -/
noncomputable def leadH_epsPrime (q : ℕ) (α : GaussianInt) : GaussianInt :=
  if h : q.Prime then
    if q = 2 then leadH_epsTwo α
    else if q % 4 = 1 then @leadH_epsQ q ⟨h⟩ α
    else leadH_epsNegOne α * @leadH_epsQ q ⟨h⟩ α
  else 1

theorem leadH_good_epsPrime (q : ℕ) (hq : q.Prime) :
    leadH_Good (q : ℤ) (leadH_epsPrime q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · have e : leadH_epsPrime q = leadH_epsTwo := by
      funext α
      unfold leadH_epsPrime
      rw [dif_pos hq, if_pos hq2]
    rw [e, hq2]
    exact_mod_cast leadH_good_two
  · have hgood := leadH_good_prime q hq2
    by_cases h1 : q % 4 = 1
    · have e : leadH_epsPrime q = leadH_epsQ q := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_pos h1]
      rw [e]
      rw [if_pos h1] at hgood
      exact hgood
    · have e : leadH_epsPrime q = fun α ↦ leadH_epsNegOne α * leadH_epsQ q α := by
        funext α
        unfold leadH_epsPrime
        rw [dif_pos hq, if_neg hq2, if_neg h1]
      rw [e]
      rw [if_neg h1] at hgood
      have h2 := leadH_good_mul leadH_good_neg_one hgood
      have e2 : (-1 : ℤ) * -(q : ℤ) = q := by ring
      rw [e2] at h2
      exact h2

/-- The quartic Hecke character of a nonzero natural number: the product of the characters of
its prime factors. -/
noncomputable def leadH_epsNat (n : ℕ) (α : GaussianInt) : GaussianInt :=
  n.factorization.prod fun q k ↦ leadH_epsPrime q α ^ k

lemma leadH_epsNat_one (α : GaussianInt) : leadH_epsNat 1 α = 1 := by
  unfold leadH_epsNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma leadH_epsNat_prime_mul {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (α : GaussianInt) :
    leadH_epsNat (p * n) α = leadH_epsPrime p α * leadH_epsNat n α := by
  unfold leadH_epsNat
  have h1 : (Finsupp.single p 1 + n.factorization).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) *
        n.factorization.prod (fun q k ↦ leadH_epsPrime q α ^ k) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single p 1).prod (fun q k ↦ leadH_epsPrime q α ^ k) =
      leadH_epsPrime p α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hp.ne_zero hn, hp.factorization, h1, h2, pow_one]

theorem leadH_good_epsNat (n : ℕ) (hn : n ≠ 0) : leadH_Good (n : ℤ) (leadH_epsNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : leadH_epsNat 1 = fun _ ↦ 1 := funext leadH_epsNat_one
    rw [e]
    exact_mod_cast leadH_good_one
  | prime_mul p n hp ih =>
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : leadH_epsNat (p * n) = fun α ↦ leadH_epsPrime p α * leadH_epsNat n α :=
      funext (leadH_epsNat_prime_mul hp hn0)
    rw [e, Nat.cast_mul]
    exact leadH_good_mul (leadH_good_epsPrime p hp) (ih hn0)

/-- The quartic Hecke character of a nonzero integer. -/
noncomputable def leadH_eps (a : ℤ) (α : GaussianInt) : GaussianInt :=
  (if a < 0 then leadH_epsNegOne α else 1) * leadH_epsNat a.natAbs α

/-- **The explicit quartic Hecke character of a nonzero integer.** -/
theorem leadH_good_eps (a : ℤ) (ha : a ≠ 0) : leadH_Good a (leadH_eps a) := by
  have hnat := leadH_good_epsNat a.natAbs (Int.natAbs_ne_zero.mpr ha)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have e : leadH_eps a = fun α ↦ leadH_epsNegOne α * leadH_epsNat a.natAbs α := by
      funext α
      unfold leadH_eps
      rw [if_pos hneg]
    have h2 := leadH_good_mul leadH_good_neg_one hnat
    have e2 : (-1 : ℤ) * (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
      ring
    rw [e2] at h2
    rw [e]
    exact h2
  · have e : leadH_eps a = leadH_epsNat a.natAbs := by
      funext α
      unfold leadH_eps
      rw [if_neg (not_lt.mpr hpos.le), one_mul]
    have e2 : (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [e2] at hnat
    rw [e]
    exact hnat

/-! ### The period -/

lemma leadH_epsNegOne_periodic (u v N : ℤ) (hN : (4 : ℤ) ∣ N) :
    leadH_epsNegOne ⟨u + N, v⟩ = leadH_epsNegOne ⟨u, v⟩ ∧
      leadH_epsNegOne ⟨u, v + N⟩ = leadH_epsNegOne ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsNegOne
  refine ⟨rfl, ?_⟩
  have h : (v + 4 * c) % 4 = v % 4 := by omega
  simp only [h]

lemma leadH_epsTwo_periodic (u v N : ℤ) (hN : (8 : ℤ) ∣ N) :
    leadH_epsTwo ⟨u + N, v⟩ = leadH_epsTwo ⟨u, v⟩ ∧
      leadH_epsTwo ⟨u, v + N⟩ = leadH_epsTwo ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsTwo
  refine ⟨rfl, ?_⟩
  apply cm2E_unit_congr
  show (-(v + 8 * c)) % 8 = (-v) % 8
  omega

lemma leadH_epsQ_periodic (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    leadH_epsQ q ⟨u + N, v⟩ = leadH_epsQ q ⟨u, v⟩ ∧
      leadH_epsQ q ⟨u, v + N⟩ = leadH_epsQ q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadH_epsQ
  rw [(leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).1,
    (leadH_Lam_periodic _ (leadH_I_mul_self q) u v c).2]
  exact ⟨rfl, rfl⟩

lemma leadH_epsPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (8 * (q : ℤ)) ∣ N) :
    leadH_epsPrime q ⟨u + N, v⟩ = leadH_epsPrime q ⟨u, v⟩ ∧
      leadH_epsPrime q ⟨u, v + N⟩ = leadH_epsPrime q ⟨u, v⟩ := by
  have h8 : (8 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have h4 : (4 : ℤ) ∣ N := (by norm_num : (4 : ℤ) ∣ 8).trans h8
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold leadH_epsPrime
  by_cases h : q.Prime
  · simp only [dif_pos h]
    by_cases hq2 : q = 2
    · simp only [if_pos hq2]
      exact leadH_epsTwo_periodic u v N h8
    · by_cases h1 : q % 4 = 1
      · simp only [if_neg hq2, if_pos h1]
        exact @leadH_epsQ_periodic q ⟨h⟩ u v N hq
      · simp only [if_neg hq2, if_neg h1]
        obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v N h4
        obtain ⟨b1, b2⟩ := @leadH_epsQ_periodic q ⟨h⟩ u v N hq
        exact ⟨by rw [a1, b1], by rw [a2, b2]⟩
  · simp only [dif_neg h]
    exact ⟨trivial, trivial⟩

lemma leadH_epsNat_periodic (n : ℕ) (u v N : ℤ) (hN : (8 * (n : ℤ)) ∣ N) :
    leadH_epsNat n ⟨u + N, v⟩ = leadH_epsNat n ⟨u, v⟩ ∧
      leadH_epsNat n ⟨u, v + N⟩ = leadH_epsNat n ⟨u, v⟩ := by
  have hq : ∀ q ∈ n.factorization.support, (8 * (q : ℤ)) ∣ N := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 8
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold leadH_epsNat
  constructor
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).1]
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadH_epsPrime_periodic q u v N (hq q hqs)).2]

/-- The explicit character of `a` is periodic of period `8 * a`. -/
theorem leadH_eps_periodic (a u v k : ℤ) :
    leadH_eps a ⟨u + 8 * a * k, v⟩ = leadH_eps a ⟨u, v⟩ ∧
      leadH_eps a ⟨u, v + 8 * a * k⟩ = leadH_eps a ⟨u, v⟩ := by
  have h1 : (8 * (a.natAbs : ℤ)) ∣ 8 * a * k := by
    rw [mul_assoc]
    exact mul_dvd_mul_left 8 ((Int.natAbs_dvd.mpr dvd_rfl).mul_right k)
  have h4 : (4 : ℤ) ∣ 8 * a * k := ⟨2 * a * k, by ring⟩
  obtain ⟨a1, a2⟩ := leadH_epsNegOne_periodic u v _ h4
  obtain ⟨b1, b2⟩ := leadH_epsNat_periodic a.natAbs u v _ h1
  unfold leadH_eps
  exact ⟨by rw [a1, b1], by rw [a2, b2]⟩

/-- The weights attached to the explicit character of `a` are periodic of period `8 * |a|`. -/
theorem leadH_isPeriodic2_eps (a : ℤ) :
    OMATW.IsPeriodic2 (8 * a.natAbs) (leadH_phiA (leadH_eps a)) ∧
      OMATW.IsPeriodic2 (8 * a.natAbs) (leadH_phiB (leadH_eps a)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((8 * a.natAbs : ℕ) : ℤ) = 8 * a * k := by
    rcases le_total 0 a with h | h
    · refine ⟨1, ?_⟩
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg h]
      norm_num
    · refine ⟨-1, ?_⟩
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_nonpos h]
      norm_num
  have h4 : ∀ u : ℤ, (u + ((8 * a.natAbs : ℕ) : ℤ)) % 4 = u % 4 := by
    intro u
    push_cast
    omega
  have h2 : ∀ v : ℤ, (v + ((8 * a.natAbs : ℕ) : ℤ)) % 2 = v % 2 := by
    intro v
    push_cast
    omega
  constructor
  · intro u v
    unfold leadH_phiA
    rw [h4, h2, hk, (leadH_eps_periodic a u v k).1, (leadH_eps_periodic a u v k).2]
    exact ⟨rfl, rfl⟩
  · intro u v
    unfold leadH_phiB
    rw [h4, h2, hk, (leadH_eps_periodic a u v k).1, (leadH_eps_periodic a u v k).2]
    exact ⟨rfl, rfl⟩

/-! ### The explicit formula for the coefficients -/

/-- **The coefficients of the L-function of `y² = x³ + a x`**, for an integer `a` that is not
divisible by a fourth power of a prime: the coefficient of index `m` is the sum over the
Gaussian integers `α = u + v i` of norm `m` with `u ≡ 1 (mod 4)` and `v` even of the real part of
`leadH_eps a α * α`. -/
theorem leadH_LFunction_j1728_explicit (a : ℤ) (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a)
    (m : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction m =
      leadH_coeff (leadH_eps a) m := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 2 Nat.prime_two (dvd_zero _)
  exact leadH_LFunction_eq a ha (leadH_good_eps a ha0) m

/-- The same coefficients as an explicit lattice sum with weights of period `8 * |a|`. -/
theorem leadH_LFunction_eq_latticeCoeff_explicit (a : ℤ)
    (ha : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ a) :
    OMATW.IsPeriodic2 (8 * a.natAbs) (leadH_phiA (leadH_eps a)) ∧
      OMATW.IsPeriodic2 (8 * a.natAbs) (leadH_phiB (leadH_eps a)) ∧
      ∀ m : ℕ, (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction m =
        OMATW.latticeCoeff (leadH_phiA (leadH_eps a)) (leadH_phiB (leadH_eps a)) m := by
  refine ⟨(leadH_isPeriodic2_eps a).1, (leadH_isPeriodic2_eps a).2, fun m ↦ ?_⟩
  rw [leadH_LFunction_j1728_explicit a ha m, leadH_coeff_eq_latticeCoeff]

/-- Consistency with the library: for `a = -2` the coefficients attached to the explicit
character are the coefficients `OMACM2.cm2Coeff` of the curve `y² = x³ - 2 x`. -/
theorem leadH_coeff_eps_neg_two (m : ℕ) :
    leadH_coeff (leadH_eps (-2)) m = OMACM2.cm2Coeff m := by
  have h := leadH_LFunction_j1728_explicit (-2) (by
    intro p hp hd
    have h1 : (p : ℤ) ^ 4 ∣ 2 := dvd_neg.mp hd
    have h2 : (p : ℤ) ^ 4 ≤ 2 := Int.le_of_dvd (by norm_num) h1
    have h3 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h3 4]) m
  rw [← h]
  have h2 := OMACM2.LFunction_E2_eq m
  simpa using h2

/-- The coefficients of the L-function of an elliptic curve over the rationals with
`j`-invariant `1728`: for some integer `b` that is not divisible by a fourth power of a prime,
they are the coefficients attached to the explicit character of `b`, an explicit lattice sum with
weights of period `8 * |b|`. -/
theorem leadH_LFunction_of_j_eq_1728_explicit (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j = 1728) :
    ∃ b : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ b) ∧ ∀ m : ℕ,
      E.LFunction m = leadH_coeff (leadH_eps b) m ∧
      E.LFunction m =
        OMATW.latticeCoeff (leadH_phiA (leadH_eps b)) (leadH_phiB (leadH_eps b)) m := by
  obtain ⟨C, b, hb, h⟩ := leadH_exists_variableChange_of_j_eq_1728 E hj
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb 2 Nat.prime_two (dvd_zero _)
  have hL := leadH_LFunction_eq_of_variableChange E C b hb h (leadH_good_eps b hb0)
  refine ⟨b, hb, fun m ↦ ⟨hL m, ?_⟩⟩
  rw [hL m, leadH_coeff_eq_latticeCoeff]

end OMAQR
