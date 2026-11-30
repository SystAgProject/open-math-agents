import FormalConjectures.Millennium.BSD
import Mathlib

/-
# The weak Birch and Swinnerton-Dyer conjecture for the elliptic curve y^2 = x^3 - 4x

A checked special case of the catalogue statement WeierstrassCurve.Affine.Rat.weakBSD
(FormalConjectures/Millennium/BSD.lean), produced during the live event of 29-30 November 2026.

Main theorem (end of the file):

  theorem OMACM.weakBSD_E4 : WeierstrassCurve.Affine.NumberField.WeakBSD OMACM.E4

where  E4 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -4, 0⟩  is the curve y^2 = x^3 - 4x (conductor 64, the
congruent number curve of n = 2), and WeakBSD is the definition of the catalogue file: there is a function
L : ℂ → ℂ, meromorphic on the plane, equal to the L-series of Mathlib (WeierstrassCurve.LSeries) on the
half-plane Re s > 3/2, whose order at s = 1 is the rank of the group of rational points. Here both are 0.
The last declaration of the file checks that the theorem is the instance of the catalogue statement at E4.

Axioms of the main theorem: propext, Classical.choice, Quot.sound. No other import than the catalogue file
(for its definitions) and Mathlib. Lean 4.33.1 and the Mathlib pin of the repository; the file compiles in
about ten seconds.

Structure of the proof (one namespace or section per part):

  OMAHecke    the coefficients of the L-function of Mathlib form a multiplicative arithmetic function, and
              its value at p^k is the coefficient of index k of the local power series at p.
  OMABridge, OMAAE.bridge
              good primes: for a prime p not dividing the discriminant of an integral model W of E, the
              coefficient at p is p + 1 - #W(F_p), and the coefficients at the powers of p satisfy the Hecke
              recursion. (The invariance of the reduction under a change of minimal model follows the first
              sections of the reduction file WeierstrassCurve.Affine.NumberField.weakBSD.R1 of the repository.)
  A (cmA_)    E4(ℚ) is finite: every rational point has y = 0 (Fermat: v^2 = u^4 + 1 has no solution with
              u ≠ 0, from Mathlib's not_fermat_42). Hence the rank is 0.
  B (cmB_)    Jacobsthal sums: for an odd prime p, #E4(F_p) = p + 1 if p ≡ 3 (mod 4), and
              p + 1 - #E4(F_p) = 2A with A^2 + B^2 = p if p ≡ 1 (mod 4).
  C (cmC_)    #E4(F_p) ≡ p - 1 (mod 8) for p ≡ 1 (mod 4) (orbits of a group of order 8), which fixes
              A ≡ 1 (mod 4).
  D (cmD_)    the theta coefficients cmCoeff n = sum of a over a^2 + b^2 = n, a ≡ 1 (mod 4), b even:
              multiplicativity and values at prime powers (arithmetic of the Gaussian integers).
  E (OMACME)  the prime 2: the equation is minimal at 2 with additive reduction, so the coefficients of the
              L-function at the powers of 2 vanish.
  F (cmF_)    the theta series sum cmCoeff n exp(-pi n t / 4) is a product of two one-variable theta kernels
              of Mathlib (HurwitzZeta), hence the functional equation theta(1/t) = t^2 theta(t), and it is
              positive.
  G (cmG_)    Hecke's argument: such a functional equation gives an entire continuation of the Dirichlet
              series (Mellin transform), and positivity of theta gives a nonzero value at s = 1.
  H (cmH_)    absolute convergence of the Dirichlet series for Re s > 3/2.
  glue        LFunction_E4_eq : E4.LFunction n = cmCoeff n for all n, then weakBSD_E4.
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

/-- The theorem is the instance of the catalogue statement `WeierstrassCurve.Affine.Rat.weakBSD`
at the curve `E4`. -/
example : type_of% (@WeierstrassCurve.Affine.Rat.weakBSD OMACM.E4 OMACM.isElliptic_E4) :=
  OMACM.weakBSD_E4
