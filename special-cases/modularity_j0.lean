import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
import Mathlib

/-
Modularity of the curves y^2 = x^3 + B (complex multiplication by the Eisenstein integers Z[omega],
omega = (-1 + sqrt(-3))/2), in the coefficient form of step H1 of the reduction
WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.

W' is the given model, the level is N = 3 m^2 with m = 144 |B|, and the cusp form is the theta series
f = sum b(n) q^n of the Hecke character of the curve, written as a weight phi on Z^2 (the point (x, y)
stands for x + y omega, of norm x^2 - x y + y^2): b(n) is one sixth of the sum of phi(x, y) (x + y omega)
over the points of norm n. The file has two parts and a two-line conclusion.

Part 1 (namespaces OMAJ0, OMAStepA): the arithmetic. The number of points of y^2 = x^3 + B modulo a prime
p not dividing 6 B is p + 1 - b(p) (Jacobi sums of a cubic and a quadratic character); the cubic
reciprocity law with its supplement, proved from the Gauss and Jacobi sums of Mathlib, and quadratic
reciprocity make the sextic symbol of 4 B a character, periodic modulo 144 |B|; the weight picks up the
quadratic character modulo 3 on rational integers; b is multiplicative, satisfies the Hecke relations
at the primes not dividing m and vanishes at the powers of the primes dividing m. The conclusion
OMAStepA.main_of_theta is the step, with the existence of the cusp form as a hypothesis.

Part 2 (namespace OMAStepE): the analysis, Hecke's theorem for the Eisenstein lattice. The theta series
of a weight on Z^2, periodic modulo m, that picks up the quadratic character modulo 3 when its argument
is multiplied by a rational integer prime to m, is a cusp form of weight 2 on Gamma0(3 m^2). It rests
on one inversion formula with characteristic on the hexagonal lattice (two cosets of the rectangular
lattice Z + Z sqrt(-3)), from the functional equations of the two-variable Jacobi theta function of
Mathlib and of its derivative. For an element of Gamma0(3 m^2) a translation makes the lower right
entry a prime p > 3 (primes in arithmetic progressions, in Mathlib), the sum is split modulo m p, the
Fourier transform factors by the Chinese remainder theorem, and the Gauss sum of the norm form modulo p
is (p/3) p. The same computation at every element of SL(2, Z) gives the vanishing at the cusps.

Only Mathlib is used. Nothing in this file is taken from the proof of another step, except eight
elementary lemmas on finite fields and Gauss sums at the beginning of Part 1 that also occur in my
proof of the step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1, and the general
lemmas of Part 2 that it shares with my proof of the step
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H2 (the square lattice).
-/

/-
The arithmetic half of the modularity of the curves y^2 = x^3 + B (coefficient form), with
Hecke's theta theorem for the Eisenstein lattice as one explicit hypothesis:
OMAStepA.main_of_theta.

Outline. The Eisenstein integers Z[w], w^2 = -1 - w, are QuadraticAlgebra Z (-1) (-1); the
pair (u, v) is u + v w, of norm u^2 - u v + v^2 (leadE_nm). The index set is u = 1, v = 0 mod 3
(one associate of every element prime to 3). The character is epsA (4 B): the Jacobi symbol of
4 B at the norm (zero at even norms) times the cubic residue symbols of the prime factors of
4 B (leadE_cq q for q different from 3, by the cubic reciprocity law proved with the Gauss and
Jacobi sums of Mathlib in characteristic q; leadE_c3 for q = 3, the supplementary law). It is
multiplicative on the index set, periodic of period 36 |4 B| and equal to 1 at the rational
integers prime to 6 B. The weight is phi (x, y) = unit^(-1) * epsA (alpha) for x + y w =
unit * alpha with alpha in the index set, and 0 if x + y w is not prime to 3. The normalised
norm sums are the sums leadE_coeff of epsA (alpha) * alpha over the alpha of given norm in the
index set: they are multiplicative, vanish at the powers of the primes dividing 6 B, satisfy
the Hecke recursion at the other primes, and at a prime p not dividing 6 B they are
p + 1 - (number of points modulo p) (point count by Jacobi sums: leadE_trace_eq,
leadE_trace_inert). The model W' is the given one.

Reused material. Everything is new here except the first eight lemmas of the namespace OMAJ0
(elementary facts on finite fields and Gauss sums), which also occur in the proof of the step
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1 of this repository. Only
Mathlib is used.
-/

namespace OMAJ0

theorem leadE_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

lemma leadE_sum_pow_mul_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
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

lemma leadE_natCast_ne_zero {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K]
    [CharP K q] (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

lemma leadE_isUnit_natCast {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

theorem leadE_gaussSum_frob {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K]
    [CharP K q] (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := leadE_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

lemma leadE_intCast_pow {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (n : ℤ) :
    ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

lemma leadE_intCast_pow_sub_one {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q]
    {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := by
    intro h
    exact hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have h := leadE_intCast_pow (K := K) (q := q) n
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact h

lemma leadE_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  have : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩

abbrev leadE_Eis : Type := QuadraticAlgebra ℤ (-1) (-1)

def leadE_nm (z : leadE_Eis) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

lemma leadE_nm_eq_norm (z : leadE_Eis) : leadE_nm z = QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def, leadE_nm]
  ring

lemma leadE_nm_mul (z w : leadE_Eis) : leadE_nm (z * w) = leadE_nm z * leadE_nm w := by
  rw [leadE_nm_eq_norm, leadE_nm_eq_norm, leadE_nm_eq_norm, map_mul]

lemma leadE_nm_one : leadE_nm 1 = 1 := by
  rw [leadE_nm_eq_norm, map_one]

lemma leadE_nm_zero : leadE_nm 0 = 0 := by
  rw [leadE_nm_eq_norm, QuadraticAlgebra.norm_zero]

lemma leadE_nm_star (z : leadE_Eis) : leadE_nm (star z) = leadE_nm z := by
  rw [leadE_nm_eq_norm, leadE_nm_eq_norm, QuadraticAlgebra.norm_star]

lemma leadE_nm_neg (z : leadE_Eis) : leadE_nm (-z) = leadE_nm z := by
  rw [leadE_nm_eq_norm, leadE_nm_eq_norm, QuadraticAlgebra.norm_neg]

lemma leadE_nm_intCast (n : ℤ) : leadE_nm (n : leadE_Eis) = n ^ 2 := by
  show n ^ 2 - n * 0 + 0 ^ 2 = n ^ 2
  ring

lemma leadE_nm_natCast (n : ℕ) : leadE_nm (n : leadE_Eis) = (n : ℤ) ^ 2 := by
  show (n : ℤ) ^ 2 - (n : ℤ) * 0 + 0 ^ 2 = (n : ℤ) ^ 2
  ring

lemma leadE_nm_mk (u v : ℤ) : leadE_nm (⟨u, v⟩ : leadE_Eis) = u ^ 2 - u * v + v ^ 2 := rfl

lemma leadE_nm_nonneg (z : leadE_Eis) : 0 ≤ leadE_nm z := by
  unfold leadE_nm
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

lemma leadE_nm_eq_zero_iff (z : leadE_Eis) : leadE_nm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold leadE_nm at h
    have h1 : z.re = 0 := by nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
    exact QuadraticAlgebra.ext h1 h2
  · rintro rfl
    exact leadE_nm_zero

lemma leadE_nm_pos {z : leadE_Eis} (hz : z ≠ 0) : 0 < leadE_nm z :=
  lt_of_le_of_ne (leadE_nm_nonneg z) (fun h ↦ hz ((leadE_nm_eq_zero_iff z).mp h.symm))

lemma leadE_mul_star (z : leadE_Eis) : z * star z = ((leadE_nm z : ℤ) : leadE_Eis) := by
  rw [leadE_nm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, eq_intCast]

lemma leadE_intCast_dvd (n : ℤ) (z : leadE_Eis) :
    (n : leadE_Eis) ∣ z ↔ n ∣ z.re ∧ n ∣ z.im := by
  rw [← eq_intCast (algebraMap ℤ leadE_Eis) n]
  exact QuadraticAlgebra.algebraMap_dvd_iff

def leadE_quot (z w : leadE_Eis) : leadE_Eis :=
  ⟨(2 * (z * star w).re + leadE_nm w) / (2 * leadE_nm w),
    (2 * (z * star w).im + leadE_nm w) / (2 * leadE_nm w)⟩

lemma leadE_quot_zero (z : leadE_Eis) : leadE_quot z 0 = 0 := by
  unfold leadE_quot
  rw [leadE_nm_zero, mul_zero, Int.ediv_zero, Int.ediv_zero]
  rfl

lemma leadE_round_aux (X Y n : ℤ) (hn : 0 < n) :
    4 * ((X - (2 * X + n) / (2 * n) * n) ^ 2 -
      (X - (2 * X + n) / (2 * n) * n) * (Y - (2 * Y + n) / (2 * n) * n) +
        (Y - (2 * Y + n) / (2 * n) * n) ^ 2) ≤ 3 * n ^ 2 := by
  have h2n : (0 : ℤ) < 2 * n := by linarith
  have hq1 := Int.emod_add_mul_ediv (2 * X + n) (2 * n)
  have hq1a := Int.emod_nonneg (2 * X + n) h2n.ne'
  have hq1b := Int.emod_lt_of_pos (2 * X + n) h2n
  have hq2 := Int.emod_add_mul_ediv (2 * Y + n) (2 * n)
  have hq2a := Int.emod_nonneg (2 * Y + n) h2n.ne'
  have hq2b := Int.emod_lt_of_pos (2 * Y + n) h2n
  generalize (2 * X + n) / (2 * n) = q1 at hq1 ⊢
  generalize (2 * Y + n) / (2 * n) = q2 at hq2 ⊢
  generalize (2 * X + n) % (2 * n) = e1 at hq1 hq1a hq1b
  generalize (2 * Y + n) % (2 * n) = e2 at hq2 hq2a hq2b
  have ha1 : -n ≤ 2 * (X - q1 * n) := by linarith
  have ha2 : 2 * (X - q1 * n) < n := by linarith
  have hb1 : -n ≤ 2 * (Y - q2 * n) := by linarith
  have hb2 : 2 * (Y - q2 * n) < n := by linarith
  generalize X - q1 * n = a at ha1 ha2 ⊢
  generalize Y - q2 * n = b at hb1 hb2 ⊢
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * a) (by linarith : (0 : ℤ) ≤ n + 2 * a),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * b) (by linarith : (0 : ℤ) ≤ n + 2 * b),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * a) (by linarith : (0 : ℤ) ≤ n + 2 * b),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * a) (by linarith : (0 : ℤ) ≤ n - 2 * b)]

lemma leadE_nm_rem_lt (z : leadE_Eis) {w : leadE_Eis} (hw : w ≠ 0) :
    leadE_nm (z - w * leadE_quot z w) < leadE_nm w := by
  have hn : 0 < leadE_nm w := leadE_nm_pos hw
  have hrem : (z - w * leadE_quot z w) * star w =
      (⟨(z * star w).re - (leadE_quot z w).re * leadE_nm w,
        (z * star w).im - (leadE_quot z w).im * leadE_nm w⟩ : leadE_Eis) := by
    have e1 : (z - w * leadE_quot z w) * star w = z * star w - leadE_quot z w * (w * star w) := by
      ring
    rw [e1, leadE_mul_star]
    refine QuadraticAlgebra.ext ?_ ?_
    · show (z * star w - leadE_quot z w * ((leadE_nm w : ℤ) : leadE_Eis)).re =
        (z * star w).re - (leadE_quot z w).re * leadE_nm w
      simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, Int.cast_id]
      ring
    · show (z * star w - leadE_quot z w * ((leadE_nm w : ℤ) : leadE_Eis)).im =
        (z * star w).im - (leadE_quot z w).im * leadE_nm w
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, Int.cast_id]
      ring
  have hnm : leadE_nm (z - w * leadE_quot z w) * leadE_nm w =
      ((z * star w).re - (leadE_quot z w).re * leadE_nm w) ^ 2 -
        ((z * star w).re - (leadE_quot z w).re * leadE_nm w) *
          ((z * star w).im - (leadE_quot z w).im * leadE_nm w) +
        ((z * star w).im - (leadE_quot z w).im * leadE_nm w) ^ 2 := by
    have h := congrArg leadE_nm hrem
    rw [leadE_nm_mul, leadE_nm_star, leadE_nm_mk] at h
    exact h
  have h4 := leadE_round_aux (z * star w).re (z * star w).im (leadE_nm w) hn
  have e1 : (leadE_quot z w).re =
      (2 * (z * star w).re + leadE_nm w) / (2 * leadE_nm w) := rfl
  have e2 : (leadE_quot z w).im =
      (2 * (z * star w).im + leadE_nm w) / (2 * leadE_nm w) := rfl
  rw [← e1, ← e2, ← hnm] at h4
  by_contra hcon
  push Not at hcon
  have h5 : leadE_nm w * leadE_nm w ≤ leadE_nm (z - w * leadE_quot z w) * leadE_nm w :=
    mul_le_mul_of_nonneg_right hcon hn.le
  nlinarith

instance leadE_instEuclideanDomain : EuclideanDomain leadE_Eis :=
  { (inferInstance : CommRing leadE_Eis), (inferInstance : Nontrivial leadE_Eis) with
    quotient := leadE_quot
    remainder := fun z w ↦ z - w * leadE_quot z w
    quotient_zero := leadE_quot_zero
    quotient_mul_add_remainder_eq := fun z w ↦ by ring
    r := fun z w ↦ (leadE_nm z).natAbs < (leadE_nm w).natAbs
    r_wellFounded := (measure (fun z : leadE_Eis ↦ (leadE_nm z).natAbs)).wf
    remainder_lt := fun z w hw ↦ by
      have h := leadE_nm_rem_lt z hw
      have h0 := leadE_nm_nonneg (z - w * leadE_quot z w)
      show (leadE_nm (z - w * leadE_quot z w)).natAbs < (leadE_nm w).natAbs
      omega
    mul_left_not_lt := fun z w hw ↦ by
      have h := leadE_nm_pos hw
      have h0 := leadE_nm_nonneg z
      show ¬ (leadE_nm (z * w)).natAbs < (leadE_nm z).natAbs
      rw [leadE_nm_mul, Int.natAbs_mul]
      have h1 : 1 ≤ (leadE_nm w).natAbs := by omega
      have h2 : (leadE_nm z).natAbs * 1 ≤ (leadE_nm z).natAbs * (leadE_nm w).natAbs :=
        Nat.mul_le_mul_left _ h1
      omega }

lemma leadE_nm_eq_one_iff (u : leadE_Eis) : leadE_nm u = 1 ↔ IsUnit u := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← leadE_nm_eq_norm, Int.isUnit_iff]
  have h := leadE_nm_nonneg u
  constructor
  · intro h1
    exact Or.inl h1
  · rintro (h1 | h1)
    · exact h1
    · omega

lemma leadE_unit_cases {u : leadE_Eis} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, -1⟩ ∨ u = ⟨1, 1⟩ := by
  have h := (leadE_nm_eq_one_iff u).mpr hu
  obtain ⟨a, b⟩ := u
  rw [leadE_nm_mk] at h
  have ha1 : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg b]
  have hb1 : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma leadE_mod_mul {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) (hc : c % 3 = 1)
    (hd : d % 3 = 0) :
    (a * c + -1 * b * d) % 3 = 1 ∧ (a * d + b * c + -1 * b * d) % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 3 * k + 1 := ⟨c / 3, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have h1 : (3 * a' + 1) * (3 * c' + 1) + -1 * (3 * b') * (3 * d')
      = 3 * (3 * (a' * c') + a' + c' - 3 * (b' * d')) + 1 := by ring
  have h2 : (3 * a' + 1) * (3 * d') + 3 * b' * (3 * c' + 1) + -1 * (3 * b') * (3 * d')
      = 3 * (3 * (a' * d') + d' + 3 * (b' * c') + b' - 3 * (b' * d')) := by ring
  rw [h1, h2]
  constructor <;> omega

lemma leadE_mod_cancel {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (h1 : (a * c + -1 * b * d) % 3 = 1) (h2 : (a * d + b * c + -1 * b * d) % 3 = 0) :
    c % 3 = 1 ∧ d % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e1 : (3 * a' + 1) * c + -1 * (3 * b') * d = 3 * (a' * c - b' * d) + c := by ring
  have e2 : (3 * a' + 1) * d + 3 * b' * c + -1 * (3 * b') * d =
      3 * (a' * d + b' * c - b' * d) + d := by ring
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> omega

lemma leadE_mod_norm {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) :
    (a ^ 2 - a * b + b ^ 2) % 3 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e : (3 * a' + 1) ^ 2 - (3 * a' + 1) * (3 * b') + (3 * b') ^ 2
      = 3 * (3 * (a' * a') + 2 * a' - 3 * (a' * b') - b' + 3 * (b' * b')) + 1 := by ring
  rw [e]
  omega

lemma leadE_mod_norm_ne_two (a b : ℤ) : (a ^ 2 - a * b + b ^ 2) % 3 ≠ 2 := by
  obtain ⟨k, r, rfl, hr⟩ : ∃ k r : ℤ, a = 3 * k + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨a / 3, a % 3, by omega, by omega⟩
  obtain ⟨l, s, rfl, hs⟩ : ∃ l s : ℤ, b = 3 * l + s ∧ (s = 0 ∨ s = 1 ∨ s = 2) :=
    ⟨b / 3, b % 3, by omega, by omega⟩
  have e : (3 * k + r) ^ 2 - (3 * k + r) * (3 * l + s) + (3 * l + s) ^ 2 =
      3 * (3 * k ^ 2 + 2 * k * r - 3 * k * l - k * s - l * r + 3 * l ^ 2 + 2 * l * s) +
        (r ^ 2 - r * s + s ^ 2) := by ring
  rw [e]
  generalize 3 * k ^ 2 + 2 * k * r - 3 * k * l - k * s - l * r + 3 * l ^ 2 + 2 * l * s = c
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

lemma leadE_mod_cases {a b : ℤ} (h : (a ^ 2 - a * b + b ^ 2) % 3 ≠ 0) :
    (a % 3 = 1 ∧ b % 3 = 0) ∨ (a % 3 = 2 ∧ b % 3 = 0) ∨ (a % 3 = 0 ∧ b % 3 = 1) ∨
      (a % 3 = 0 ∧ b % 3 = 2) ∨ (a % 3 = 1 ∧ b % 3 = 1) ∨ (a % 3 = 2 ∧ b % 3 = 2) := by
  obtain ⟨k, r, rfl, hr⟩ : ∃ k r : ℤ, a = 3 * k + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨a / 3, a % 3, by omega, by omega⟩
  obtain ⟨l, s, rfl, hs⟩ : ∃ l s : ℤ, b = 3 * l + s ∧ (s = 0 ∨ s = 1 ∨ s = 2) :=
    ⟨b / 3, b % 3, by omega, by omega⟩
  have e : (3 * k + r) ^ 2 - (3 * k + r) * (3 * l + s) + (3 * l + s) ^ 2 =
      3 * (3 * k ^ 2 + 2 * k * r - 3 * k * l - k * s - l * r + 3 * l ^ 2 + 2 * l * s) +
        (r ^ 2 - r * s + s ^ 2) := by ring
  rw [e] at h
  generalize 3 * k ^ 2 + 2 * k * r - 3 * k * l - k * s - l * r + 3 * l ^ 2 + 2 * l * s = c at h
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

lemma leadE_eq_of_associated {α β : leadE_Eis} (h : Associated α β) (ha1 : α.re % 3 = 1)
    (ha2 : α.im % 3 = 0) (hb1 : β.re % 3 = 1) (hb2 : β.im % 3 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases leadE_unit_cases u.isUnit with hu | hu | hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, QuadraticAlgebra.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb2
    simp only [QuadraticAlgebra.im_mul] at hb2
    omega
  · exfalso
    rw [hu] at hb2
    simp only [QuadraticAlgebra.im_mul] at hb2
    omega
  · exfalso
    rw [hu] at hb2
    simp only [QuadraticAlgebra.im_mul] at hb2
    omega
  · exfalso
    rw [hu] at hb2
    simp only [QuadraticAlgebra.im_mul] at hb2
    omega

lemma leadE_exists_unit {α : leadE_Eis} (h : leadE_nm α % 3 ≠ 0) :
    ∃ u : leadE_Eis, IsUnit u ∧ (u * α).re % 3 = 1 ∧ (u * α).im % 3 = 0 := by
  unfold leadE_nm at h
  have hU : ∀ u : leadE_Eis, leadE_nm u = 1 → IsUnit u := fun u hu ↦ (leadE_nm_eq_one_iff u).mp hu
  rcases leadE_mod_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, isUnit_one, ?_, ?_⟩
    · rw [one_mul]
      exact h1
    · rw [one_mul]
      exact h2
  · refine ⟨-1, isUnit_one.neg, ?_, ?_⟩
    · simp only [neg_mul, one_mul, QuadraticAlgebra.re_neg]
      omega
    · simp only [neg_mul, one_mul, QuadraticAlgebra.im_neg]
      omega
  · refine ⟨⟨-1, -1⟩, hU _ rfl, ?_, ?_⟩
    · simp only [QuadraticAlgebra.re_mul]
      omega
    · simp only [QuadraticAlgebra.im_mul]
      omega
  · refine ⟨⟨1, 1⟩, hU _ rfl, ?_, ?_⟩
    · simp only [QuadraticAlgebra.re_mul]
      omega
    · simp only [QuadraticAlgebra.im_mul]
      omega
  · refine ⟨⟨0, -1⟩, hU _ rfl, ?_, ?_⟩
    · simp only [QuadraticAlgebra.re_mul]
      omega
    · simp only [QuadraticAlgebra.im_mul]
      omega
  · refine ⟨⟨0, 1⟩, hU _ rfl, ?_, ?_⟩
    · simp only [QuadraticAlgebra.re_mul]
      omega
    · simp only [QuadraticAlgebra.im_mul]
      omega

lemma leadE_prime_of_nm {p : ℕ} (hp : p.Prime) {w : leadE_Eis} (h : leadE_nm w = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (leadE_nm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : leadE_nm a * leadE_nm b = p := by rw [← leadE_nm_mul, ← hab, h]
    have hn' : (leadE_nm a).natAbs * (leadE_nm b).natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    have ha0 := leadE_nm_nonneg a
    have hb0 := leadE_nm_nonneg b
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl ((leadE_nm_eq_one_iff a).mp (by omega))
    · right
      rw [h1] at hn'
      have h2 : (leadE_nm b).natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact (leadE_nm_eq_one_iff b).mp (by omega)

lemma leadE_prime_natCast {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) : Prime (p : leadE_Eis) := by
  apply Irreducible.prime
  rw [irreducible_iff]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hu
    have h1 := (leadE_nm_eq_one_iff _).mpr hu
    rw [leadE_nm_natCast] at h1
    have h3 : (p : ℤ) ∣ 1 := Dvd.intro_left (p : ℤ) (by linarith)
    have h4 : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  · intro a b hab
    have hn : leadE_nm a * leadE_nm b = (p : ℤ) * p := by
      rw [← leadE_nm_mul, ← hab, leadE_nm_natCast]
      ring
    have ha0 := leadE_nm_nonneg a
    have hb0 := leadE_nm_nonneg b
    have hn' : (leadE_nm a).natAbs * (leadE_nm b).natAbs = p * p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_mul, Int.natAbs_natCast]
    have hdvd : (leadE_nm a).natAbs ∣ p ^ 2 := ⟨(leadE_nm b).natAbs, by rw [hn', sq]⟩
    obtain ⟨i, hi, hpi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · rw [pow_zero] at hpi
      exact Or.inl ((leadE_nm_eq_one_iff a).mp (by omega))
    · exfalso
      rw [pow_one] at hpi
      have h3 : leadE_nm a = p := by omega
      have h4 := leadE_mod_norm_ne_two a.re a.im
      unfold leadE_nm at h3
      rw [h3] at h4
      omega
    · right
      rw [hpi, sq] at hn'
      have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have h3 : (leadE_nm b).natAbs = 1 := Nat.eq_of_mul_eq_mul_left hpp (by rw [hn', mul_one])
      exact (leadE_nm_eq_one_iff b).mp (by omega)

lemma leadE_exists_cubeRoot (p : ℕ) [Fact p.Prime] (h1 : p % 3 = 1) :
    ∃ f : ZMod p, f * f = -1 - f := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hx3 : x ^ 3 = 1 := by
    rw [← hx]
    exact pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hx
    norm_num at hx
  have h3 : ((x : ZMod p) - 1) * ((x : ZMod p) * (x : ZMod p) + (x : ZMod p) + 1) = 0 := by
    have h := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) hx3
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
    linear_combination h
  rcases mul_eq_zero.mp h3 with h | h
  · exfalso
    apply hx1
    ext
    rw [Units.val_one]
    linear_combination h
  · exact ⟨(x : ZMod p), by linear_combination h⟩

lemma leadE_exists_nm_eq_prime {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) :
    ∃ w : leadE_Eis, leadE_nm w = p ∧ w.re % 3 = 1 ∧ w.im % 3 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ := leadE_exists_cubeRoot p h1
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective f
  have hdvd : (p : ℤ) ∣ n ^ 2 + n + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hf
  have hnp : ¬ Prime (p : leadE_Eis) := by
    intro hprime
    have h2 : (p : leadE_Eis) ∣ (⟨n, -1⟩ : leadE_Eis) * star (⟨n, -1⟩ : leadE_Eis) := by
      rw [leadE_mul_star, leadE_nm_mk]
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(c : leadE_Eis), ?_⟩
      have e : n ^ 2 - n * -1 + (-1) ^ 2 = (p : ℤ) * c := by rw [← hc]; ring
      rw [e]
      push_cast
      ring
    have hcast : ((p : ℤ) : leadE_Eis) = (p : leadE_Eis) := Int.cast_natCast p
    have hp1 : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have h4 : p ∣ 1 := by exact_mod_cast h
      exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    rcases hprime.dvd_or_dvd h2 with h3 | h3
    · rw [← hcast, leadE_intCast_dvd] at h3
      exact hp1 ((dvd_neg (a := (p : ℤ)) (b := 1)).mp h3.2)
    · rw [← hcast, leadE_intCast_dvd] at h3
      have h4 : (star (⟨n, -1⟩ : leadE_Eis)).im = 1 := by
        rw [QuadraticAlgebra.im_star]
        norm_num
      rw [h4] at h3
      exact hp1 h3.2
  have hnirr : ¬ Irreducible (p : leadE_Eis) := fun h ↦ hnp h.prime
  have hnu : ¬ IsUnit (p : leadE_Eis) := by
    intro hu
    have h2 := (leadE_nm_eq_one_iff _).mpr hu
    rw [leadE_nm_natCast] at h2
    have h3 : (p : ℤ) ∣ 1 := Dvd.intro_left (p : ℤ) (by linarith)
    have h4 : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  rw [irreducible_iff] at hnirr
  push Not at hnirr
  obtain ⟨a, b, hab, hau, hbu⟩ := hnirr hnu
  have hn : leadE_nm a * leadE_nm b = (p : ℤ) * p := by
    rw [← leadE_nm_mul, ← hab, leadE_nm_natCast]
    ring
  have ha0 := leadE_nm_nonneg a
  have hb0 := leadE_nm_nonneg b
  have hn' : (leadE_nm a).natAbs * (leadE_nm b).natAbs = p * p := by
    rw [← Int.natAbs_mul, hn, Int.natAbs_mul, Int.natAbs_natCast]
  have hdvd' : (leadE_nm a).natAbs ∣ p ^ 2 := ⟨(leadE_nm b).natAbs, by rw [hn', sq]⟩
  obtain ⟨i, hi, hpi⟩ := (Nat.dvd_prime_pow hp).mp hdvd'
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hnorm : leadE_nm a = p := by
    rcases hi3 with rfl | rfl | rfl
    · exfalso
      rw [pow_zero] at hpi
      exact hau ((leadE_nm_eq_one_iff a).mp (by omega))
    · rw [pow_one] at hpi
      omega
    · exfalso
      rw [hpi, sq] at hn'
      have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have h3 : (leadE_nm b).natAbs = 1 := Nat.eq_of_mul_eq_mul_left hpp (by rw [hn', mul_one])
      exact hbu ((leadE_nm_eq_one_iff b).mp (by omega))
  obtain ⟨u, hu, hu1, hu2⟩ := leadE_exists_unit (α := a) (by rw [hnorm]; omega)
  refine ⟨u * a, ?_, hu1, hu2⟩
  rw [leadE_nm_mul, (leadE_nm_eq_one_iff u).mpr hu, one_mul, hnorm]

noncomputable def leadE_Set (n : ℕ) : Finset leadE_Eis :=
  (((Finset.Icc (-(2 * n : ℤ)) (2 * n)) ×ˢ (Finset.Icc (-(2 * n : ℤ)) (2 * n))).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = n ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : leadE_Eis))

lemma leadE_mem_set {n : ℕ} {α : leadE_Eis} :
    α ∈ leadE_Set n ↔ leadE_nm α = n ∧ α.re % 3 = 1 ∧ α.im % 3 = 0 := by
  unfold leadE_Set
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold leadE_nm at h1
    have h4 : α.re ^ 2 ≤ 2 * n := by nlinarith [sq_nonneg (α.re - α.im), sq_nonneg α.im]
    have h5 : α.im ^ 2 ≤ 2 * n := by nlinarith [sq_nonneg (α.re - α.im), sq_nonneg α.re]
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h1, h2, h3⟩, rfl⟩ <;> linarith

lemma leadE_im_sum {ι : Type*} (s : Finset ι) (f : ι → leadE_Eis) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, QuadraticAlgebra.im_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.im_add, ih]

lemma leadE_star_mem {n : ℕ} {α : leadE_Eis} (h : α ∈ leadE_Set n) : star α ∈ leadE_Set n := by
  rw [leadE_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [leadE_nm_star]; exact h1, ?_, ?_⟩
  · rw [QuadraticAlgebra.re_star]
    omega
  · rw [QuadraticAlgebra.im_star]
    omega

lemma leadE_set_eq_empty {n : ℕ} (h : n % 3 ≠ 1) : leadE_Set n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [leadE_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := leadE_mod_norm h2 h3
  unfold leadE_nm at h1
  rw [h1] at h4
  omega

lemma leadE_set_one : leadE_Set 1 = {1} := by
  ext α
  rw [leadE_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (leadE_nm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact leadE_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [leadE_nm_one, Nat.cast_one], rfl, rfl⟩

lemma leadE_mul_mem {m n : ℕ} {β γ : leadE_Eis} (hβ : β ∈ leadE_Set m) (hγ : γ ∈ leadE_Set n) :
    β * γ ∈ leadE_Set (m * n) := by
  rw [leadE_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := leadE_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [leadE_nm_mul, h1, k1, Nat.cast_mul]
  · rw [QuadraticAlgebra.re_mul]
    exact h4.1
  · rw [QuadraticAlgebra.im_mul]
    exact h4.2

lemma leadE_mem_of_mul_mem {k m : ℕ} {β γ : leadE_Eis} (hβ : β ∈ leadE_Set k)
    (h : β * γ ∈ leadE_Set (k * m)) : γ ∈ leadE_Set m := by
  rw [leadE_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk3 : (k : ℤ) % 3 = 1 := by
    rw [← h1]
    exact leadE_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [QuadraticAlgebra.re_mul] at k2
  rw [QuadraticAlgebra.im_mul] at k3
  have hM := leadE_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [leadE_nm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

lemma leadE_pow_mem {n : ℕ} {β : leadE_Eis} (hβ : β ∈ leadE_Set n) (k : ℕ) :
    β ^ k ∈ leadE_Set (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, leadE_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact leadE_mul_mem ih hβ

lemma leadE_nm_gcd {m n : ℕ} (h : m.Coprime n) {α : leadE_Eis}
    (hα : leadE_nm α = (m : ℤ) * n) :
    leadE_nm (EuclideanDomain.gcd α (m : leadE_Eis)) = m := by
  have h1 : EuclideanDomain.gcd α (m : leadE_Eis) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : leadE_Eis) ∣ (m : leadE_Eis) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : leadE_Eis)
  generalize EuclideanDomain.gcdA α (m : leadE_Eis) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : leadE_Eis) = y at hgxy
  generalize EuclideanDomain.gcd α (m : leadE_Eis) = g at h1 h2 hgxy ⊢
  have h3 : leadE_nm g ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, leadE_nm_mul]
    exact Dvd.intro _ rfl
  have h4 : leadE_nm g ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : leadE_nm (m : leadE_Eis) = (m : ℤ) * m := by rw [leadE_nm_natCast, sq]
    rw [← hm, hc, leadE_nm_mul]
    exact Dvd.intro _ rfl
  have h5 : leadE_nm g ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ leadE_nm g := by
    have h7 : ((m : ℤ) : leadE_Eis) ∣ ((leadE_nm g : ℤ) : leadE_Eis) := by
      rw [← leadE_mul_star]
      have hαα : α * star α = (m : leadE_Eis) * n := by
        rw [leadE_mul_star, hα]
        push_cast
        ring
      refine ⟨(n : leadE_Eis) * (x * star x) + α * x * star y + y * star α * star x
        + m * (y * star y), ?_⟩
      rw [hgxy, star_add, star_mul, star_mul, star_natCast]
      push_cast
      linear_combination (x * star x) * hαα
    rw [leadE_intCast_dvd] at h7
    exact h7.1
  exact Int.dvd_antisymm (leadE_nm_nonneg g) (Int.natCast_nonneg m) h5 h6

lemma leadE_exists_factor {m n : ℕ} (h : m.Coprime n) {α : leadE_Eis}
    (hα : α ∈ leadE_Set (m * n)) : ∃ β ∈ leadE_Set m, ∃ γ ∈ leadE_Set n, β * γ = α := by
  have hα' := leadE_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : leadE_nm α = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm3 : leadE_nm α % 3 = 1 := leadE_mod_norm h2 h3
  have hg := leadE_nm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : leadE_Eis) ∣ α :=
    EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : leadE_Eis) = g at hg hgdvd
  have hmn : ((m : ℤ) * n) % 3 = 1 := by
    rw [← h1']
    exact hnorm3
  have hm3 : (m : ℤ) % 3 ≠ 0 := by
    intro hm
    obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 3 * k := ⟨m / 3, by omega⟩
    rw [hk] at hmn
    have e : 3 * k * n = 3 * (k * n) := by ring
    rw [e] at hmn
    omega
  obtain ⟨u, hu, hu1, hu2⟩ := leadE_exists_unit (α := g) (by rw [hg]; exact hm3)
  have hβ : u * g ∈ leadE_Set m := by
    rw [leadE_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [leadE_nm_mul, hg, (leadE_nm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, leadE_mem_of_mul_mem hβ hα, hγ.symm⟩

lemma leadE_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : leadE_Eis} (hβ : leadE_nm β = m)
    (hγ : leadE_nm γ = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : leadE_Eis) * star β, (v : leadE_Eis) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : leadE_Eis) := by rw [leadE_mul_star, hβ]
  have h2 : γ * star γ = ((n : ℤ) : leadE_Eis) := by rw [leadE_mul_star, hγ]
  have h3 : ((u * m + v * n : ℤ) : leadE_Eis) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : leadE_Eis) * h1 + (v : leadE_Eis) * h2 + h3

lemma leadE_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : leadE_Eis}
    (hβ : β ∈ leadE_Set m) (hβ' : β' ∈ leadE_Set m) (hγ : γ ∈ leadE_Set n)
    (hγ' : γ' ∈ leadE_Set n) (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [leadE_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (leadE_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (leadE_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    leadE_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [QuadraticAlgebra.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

structure leadE_IsTwist (ψ : leadE_Eis → leadE_Eis) : Prop where
  one : ψ 1 = 1
  mul : ∀ α β : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → β.re % 3 = 1 → β.im % 3 = 0 →
    ψ (α * β) = ψ α * ψ β
  star : ∀ α : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → ψ (star α) = star (ψ α)

noncomputable def leadE_Sum (ψ : leadE_Eis → leadE_Eis) (n : ℕ) : leadE_Eis :=
  ∑ α ∈ leadE_Set n, ψ α

lemma leadE_psi_mul_mem {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {m n : ℕ}
    {β γ : leadE_Eis} (hβ : β ∈ leadE_Set m) (hγ : γ ∈ leadE_Set n) :
    ψ (β * γ) = ψ β * ψ γ := by
  rw [leadE_mem_set] at hβ hγ
  exact hψ.mul β γ hβ.2.1 hβ.2.2 hγ.2.1 hγ.2.2

lemma leadE_psi_pow {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {n : ℕ}
    {β : leadE_Eis} (hβ : β ∈ leadE_Set n) (k : ℕ) : ψ (β ^ k) = ψ β ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hψ.one]
  | succ k ih => rw [pow_succ, pow_succ, leadE_psi_mul_mem hψ (leadE_pow_mem hβ k) hβ, ih]

lemma leadE_sum_im {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) (n : ℕ) :
    (leadE_Sum ψ n).im = 0 := by
  rw [leadE_Sum, leadE_im_sum]
  have h : ∑ α ∈ leadE_Set n, (ψ (star α)).im = ∑ α ∈ leadE_Set n, (ψ α).im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact leadE_star_mem ha
    · intro a ha
      exact leadE_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  have h2 : ∑ α ∈ leadE_Set n, (ψ (star α)).im = -∑ α ∈ leadE_Set n, (ψ α).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hψ.star α (leadE_mem_set.mp hα).2.1 (leadE_mem_set.mp hα).2.2, QuadraticAlgebra.im_star]
  omega

lemma leadE_sum_eq_zero (ψ : leadE_Eis → leadE_Eis) {n : ℕ} (h : n % 3 ≠ 1) :
    leadE_Sum ψ n = 0 := by
  rw [leadE_Sum, leadE_set_eq_empty h, Finset.sum_empty]

lemma leadE_sum_one {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) :
    leadE_Sum ψ 1 = 1 := by
  rw [leadE_Sum, leadE_set_one, Finset.sum_singleton, hψ.one]

lemma leadE_sum_mul {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {m n : ℕ}
    (h : m.Coprime n) : leadE_Sum ψ (m * n) = leadE_Sum ψ m * leadE_Sum ψ n := by
  have himg : leadE_Set (m * n) = (leadE_Set m ×ˢ leadE_Set n).image
      (fun q : leadE_Eis × leadE_Eis => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := leadE_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact leadE_mul_mem hβ hγ
  have hinj : Set.InjOn (fun q : leadE_Eis × leadE_Eis => q.1 * q.2)
      ((leadE_Set m ×ˢ leadE_Set n : Finset (leadE_Eis × leadE_Eis)) :
        Set (leadE_Eis × leadE_Eis)) := by
    rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    obtain ⟨e1, e2⟩ := leadE_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
    exact Prod.ext e1 e2
  unfold leadE_Sum
  rw [himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun γ hγ =>
    leadE_psi_mul_mem hψ hβ hγ

lemma leadE_neg_prime_mem {p : ℕ} (h2 : p % 3 = 2) : -(p : leadE_Eis) ∈ leadE_Set (p * p) := by
  rw [leadE_mem_set]
  refine ⟨?_, ?_, ?_⟩
  · rw [leadE_nm_neg, leadE_nm_natCast, Nat.cast_mul, sq]
  · rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
    omega
  · rw [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
    omega

lemma leadE_sum_inert {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) (h2 : p % 3 = 2) (j : ℕ) :
    leadE_Sum ψ (p ^ (j + 2)) = ψ (-(p : leadE_Eis)) * leadE_Sum ψ (p ^ j) := by
  have hprime : Prime (p : leadE_Eis) := leadE_prime_natCast hp h2
  have hpp : -(p : leadE_Eis) ∈ leadE_Set (p * p) := leadE_neg_prime_mem h2
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : leadE_Set (p ^ (j + 2)) =
      (leadE_Set (p ^ j)).image (fun β => -(p : leadE_Eis) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := leadE_mem_set.mp hα
      have hdvd : (p : leadE_Eis) ∣ α * star α := by
        rw [leadE_mul_star, hα'.1]
        push_cast
        exact Dvd.intro (p ^ (j + 1) : leadE_Eis) (by ring)
      have hdvd' : (p : leadE_Eis) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : leadE_Eis) = (p : leadE_Eis) := Int.cast_natCast p
          rw [← e, leadE_intCast_dvd] at hd ⊢
          rw [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, dvd_neg] at hd
          obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hd
          exact ⟨⟨c + d, by rw [hd] at hc; linarith⟩, ⟨d, hd⟩⟩
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : leadE_Eis) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact leadE_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact leadE_mul_mem hpp hβ
  have hinj : Set.InjOn (fun β => -(p : leadE_Eis) * β)
      (leadE_Set (p ^ j) : Set leadE_Eis) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy
  unfold leadE_Sum
  rw [himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadE_psi_mul_mem hψ hpp hβ]

lemma leadE_not_star_dvd {p : ℕ} (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := leadE_star_mem hw
  rw [leadE_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : leadE_nm (star w) * leadE_nm c = (p : ℤ) * 1 := by
    rw [← leadE_nm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : leadE_nm c = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (leadE_nm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := leadE_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg QuadraticAlgebra.im heq
    rw [QuadraticAlgebra.im_star] at e
    omega
  have hnorm := hw.1
  unfold leadE_nm at hnorm
  rw [him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

lemma leadE_set_succ {p : ℕ} (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) (k : ℕ) :
    leadE_Set (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((leadE_Set (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ leadE_Set p := leadE_star_mem hw
  have hsprime : Prime (star w) := leadE_prime_of_nm hp (leadE_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ leadE_Set (p ^ (k + 1)) := leadE_pow_mem hw (k + 1)
  have hws : w * star w = (p : leadE_Eis) := by
    rw [leadE_mul_star, (leadE_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, leadE_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := leadE_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [leadE_mul_star, hα'.1]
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
      have hwpow' := leadE_mem_set.mp hwpow
      have hn : leadE_nm (w ^ (k + 1)) * leadE_nm (star c) = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← leadE_nm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : leadE_nm (star c) = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (leadE_nm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (leadE_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact leadE_mul_mem hs hβ

lemma leadE_sum_succ {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) (k : ℕ) :
    leadE_Sum ψ (p ^ (k + 1)) = ψ w ^ (k + 1) + star (ψ w) * leadE_Sum ψ (p ^ k) := by
  have hs : star w ∈ leadE_Set p := leadE_star_mem hw
  have hsprime : Prime (star w) := leadE_prime_of_nm hp (leadE_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (leadE_Set (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact leadE_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (leadE_Set (p ^ k) : Set leadE_Eis) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold leadE_Sum
  rw [leadE_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum,
    leadE_psi_pow hψ hw]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [leadE_psi_mul_mem hψ hs hβ, hψ.star w (leadE_mem_set.mp hw).2.1 (leadE_mem_set.mp hw).2.2]

lemma leadE_sum_prime {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) :
    leadE_Sum ψ p = ψ w + star (ψ w) := by
  have hs := leadE_sum_succ hψ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, leadE_sum_one hψ, mul_one] at hs
  exact hs

lemma leadE_sum_rec {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) (k : ℕ) :
    leadE_Sum ψ (p ^ (k + 2)) =
      (ψ w + star (ψ w)) * leadE_Sum ψ (p ^ (k + 1))
        - (ψ w * star (ψ w)) * leadE_Sum ψ (p ^ k) := by
  have h1 : leadE_Sum ψ (p ^ (k + 2)) =
      ψ w ^ (k + 2) + star (ψ w) * leadE_Sum ψ (p ^ (k + 1)) :=
    leadE_sum_succ hψ hp hw (k + 1)
  have h2 := leadE_sum_succ hψ hp hw k
  linear_combination h1 + (-(ψ w)) * h2

lemma leadE_sum_pow_eq_zero {ψ : leadE_Eis → leadE_Eis} (hψ : leadE_IsTwist ψ) {p : ℕ}
    (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) (h0 : ψ w = 0) (k : ℕ) :
    leadE_Sum ψ (p ^ (k + 1)) = 0 := by
  rw [leadE_sum_succ hψ hp hw k, h0, star_zero, zero_mul, add_zero, zero_pow (Nat.succ_ne_zero k)]

lemma leadE_mk_mem {p : ℕ} {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0)
    (h : u ^ 2 - u * v + v ^ 2 = p) : (⟨u, v⟩ : leadE_Eis) ∈ leadE_Set p := by
  rw [leadE_mem_set]
  exact ⟨h, hu, hv⟩

lemma leadE_exists_rep {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) :
    ∃ u v : ℤ, u % 3 = 1 ∧ v % 3 = 0 ∧ u ^ 2 - u * v + v ^ 2 = p := by
  obtain ⟨w, hw, hw1, hw2⟩ := leadE_exists_nm_eq_prime hp h1
  exact ⟨w.re, w.im, hw1, hw2, hw⟩

structure leadE_Good (d : ℤ) (ε : leadE_Eis → leadE_Eis) : Prop where
  one : ε 1 = 1
  mul : ∀ α β : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → β.re % 3 = 1 → β.im % 3 = 0 →
    ε (α * β) = ε α * ε β
  conj : ∀ α : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → ε (star α) = star (ε α)
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    ε ⟨u + M * k, v⟩ = ε ⟨u, v⟩ ∧ ε ⟨u, v + M * k⟩ = ε ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 2 →
    ((p : ℤ) ∣ d → ε (-(p : leadE_Eis)) = 0) ∧ (¬ (p : ℤ) ∣ d → ε (-(p : leadE_Eis)) = 1)
  split : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ u v : ℤ, u % 3 = 1 → v % 3 = 0 →
    u ^ 2 - u * v + v ^ 2 = p →
    ((p : ℤ) ∣ d → ε ⟨u, v⟩ = 0) ∧
    (¬ (p : ℤ) ∣ d → ε ⟨u, v⟩ * star (ε ⟨u, v⟩) = 1 ∧
      (((ε ⟨u, v⟩).re * v - (ε ⟨u, v⟩).im * u : ℤ) : ZMod p) * (d : ZMod p) ^ ((p - 1) / 6) =
        (v : ZMod p))

def leadE_psi (ε : leadE_Eis → leadE_Eis) (α : leadE_Eis) : leadE_Eis := ε α * α

noncomputable def leadE_coeff (ε : leadE_Eis → leadE_Eis) (n : ℕ) : ℤ :=
  (leadE_Sum (leadE_psi ε) n).re

lemma leadE_isTwist {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε) :
    leadE_IsTwist (leadE_psi ε) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leadE_psi
    rw [hε.one, one_mul]
  · intro α β h1 h2 h3 h4
    unfold leadE_psi
    rw [hε.mul α β h1 h2 h3 h4]
    ring
  · intro α h1 h2
    unfold leadE_psi
    rw [hε.conj α h1 h2, star_mul']

lemma leadE_coeff_eq_zero (ε : leadE_Eis → leadE_Eis) {n : ℕ} (h : n % 3 ≠ 1) :
    leadE_coeff ε n = 0 := by
  unfold leadE_coeff
  rw [leadE_sum_eq_zero _ h, QuadraticAlgebra.re_zero]

lemma leadE_coeff_one {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε) :
    leadE_coeff ε 1 = 1 := by
  unfold leadE_coeff
  rw [leadE_sum_one (leadE_isTwist hε)]
  rfl

lemma leadE_coeff_mul {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε) {m n : ℕ}
    (h : m.Coprime n) : leadE_coeff ε (m * n) = leadE_coeff ε m * leadE_coeff ε n := by
  unfold leadE_coeff
  rw [leadE_sum_mul (leadE_isTwist hε) h, QuadraticAlgebra.re_mul, leadE_sum_im (leadE_isTwist hε)]
  ring

lemma leadE_coeff_three_pow (ε : leadE_Eis → leadE_Eis) (j : ℕ) :
    leadE_coeff ε (3 ^ (j + 1)) = 0 := by
  apply leadE_coeff_eq_zero
  rw [pow_succ]
  omega

lemma leadE_coeff_inert (ε : leadE_Eis → leadE_Eis) {p : ℕ} (h2 : p % 3 = 2) :
    leadE_coeff ε p = 0 :=
  leadE_coeff_eq_zero ε (by omega)

lemma leadE_coeff_inert_pow_of_zero {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε)
    {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (h0 : ε (-(p : leadE_Eis)) = 0) (j : ℕ) :
    leadE_coeff ε (p ^ (j + 1)) = 0 := by
  have hψ := leadE_isTwist hε
  have h0' : leadE_psi ε (-(p : leadE_Eis)) = 0 := by
    unfold leadE_psi
    rw [h0, zero_mul]
  have hall : ∀ k : ℕ, leadE_Sum (leadE_psi ε) (p ^ (k + 1)) = 0 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      rw [zero_add, pow_one]
      exact leadE_sum_eq_zero _ (by omega)
    | one => rw [leadE_sum_inert hψ hp h2 0, h0', zero_mul]
    | more k _ _ => rw [leadE_sum_inert hψ hp h2 (k + 1), h0', zero_mul]
  unfold leadE_coeff
  rw [hall j, QuadraticAlgebra.re_zero]

lemma leadE_coeff_inert_pow_of_one {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε)
    {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (h1 : ε (-(p : leadE_Eis)) = 1) (j : ℕ) :
    leadE_coeff ε (p ^ (j + 2)) =
      leadE_coeff ε p * leadE_coeff ε (p ^ (j + 1)) - (p : ℤ) * leadE_coeff ε (p ^ j) := by
  have hψ := leadE_isTwist hε
  have h0 : leadE_coeff ε p = 0 := leadE_coeff_inert ε h2
  have h1' : leadE_psi ε (-(p : leadE_Eis)) = -(p : leadE_Eis) := by
    unfold leadE_psi
    rw [h1, one_mul]
  rw [h0, zero_mul, zero_sub]
  unfold leadE_coeff
  rw [leadE_sum_inert hψ hp h2 j, h1']
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  push_cast
  ring

lemma leadE_coeff_split_pow_of_dvd {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε)
    {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) (hpd : (p : ℤ) ∣ d) (j : ℕ) :
    leadE_coeff ε (p ^ (j + 1)) = 0 := by
  have hψ := leadE_isTwist hε
  obtain ⟨u, v, hu, hv, huv⟩ := leadE_exists_rep hp h1
  have h0 : leadE_psi ε ⟨u, v⟩ = 0 := by
    unfold leadE_psi
    rw [(hε.split p hp h1 u v hu hv huv).1 hpd, zero_mul]
  unfold leadE_coeff
  rw [leadE_sum_pow_eq_zero hψ hp (leadE_mk_mem hu hv huv) h0 j, QuadraticAlgebra.re_zero]

lemma leadE_coeff_prime_one {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε)
    {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0)
    (huv : u ^ 2 - u * v + v ^ 2 = p) :
    leadE_coeff ε p = 2 * ((ε ⟨u, v⟩).re * u - (ε ⟨u, v⟩).im * v) -
      ((ε ⟨u, v⟩).re * v + (ε ⟨u, v⟩).im * u - (ε ⟨u, v⟩).im * v) := by
  unfold leadE_coeff
  rw [leadE_sum_prime (leadE_isTwist hε) hp (leadE_mk_mem hu hv huv)]
  unfold leadE_psi
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  ring

lemma leadE_coeff_split_pow {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε)
    {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) (hpd : ¬ (p : ℤ) ∣ d) (j : ℕ) :
    leadE_coeff ε (p ^ (j + 2)) =
      leadE_coeff ε p * leadE_coeff ε (p ^ (j + 1)) - (p : ℤ) * leadE_coeff ε (p ^ j) := by
  have hψ := leadE_isTwist hε
  obtain ⟨u, v, hu, hv, huv⟩ := leadE_exists_rep hp h1
  have hw := leadE_mk_mem hu hv huv
  have hunit := ((hε.split p hp h1 u v hu hv huv).2 hpd).1
  have hnorm : (⟨u, v⟩ : leadE_Eis) * star (⟨u, v⟩ : leadE_Eis) = (p : leadE_Eis) := by
    rw [leadE_mul_star, (leadE_mem_set.mp hw).1]
    exact Int.cast_natCast p
  have h3 : leadE_psi ε ⟨u, v⟩ * star (leadE_psi ε ⟨u, v⟩) = (p : leadE_Eis) := by
    unfold leadE_psi
    rw [star_mul']
    linear_combination (⟨u, v⟩ * star (⟨u, v⟩ : leadE_Eis)) * hunit + hnorm
  have him1 := leadE_sum_im hψ (p ^ (j + 1))
  have him0 := leadE_sum_im hψ (p ^ j)
  unfold leadE_coeff
  rw [leadE_sum_rec hψ hp hw j, h3, leadE_sum_prime hψ hp hw]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  rw [him1, him0]
  push_cast
  ring

def leadE_hom {F : Type*} [CommRing F] (f : F) (hf : f * f = -1 - f) : leadE_Eis →+* F where
  toFun z := (z.re : F) + (z.im : F) * f
  map_one' := by
    show (((1 : leadE_Eis).re : ℤ) : F) + (((1 : leadE_Eis).im : ℤ) : F) * f = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp
  map_mul' z w := by
    show (((z * w).re : ℤ) : F) + (((z * w).im : ℤ) : F) * f =
      ((z.re : F) + (z.im : F) * f) * ((w.re : F) + (w.im : F) * f)
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-((z.im : F) * (w.im : F))) * hf
  map_zero' := by
    show (((0 : leadE_Eis).re : ℤ) : F) + (((0 : leadE_Eis).im : ℤ) : F) * f = 0
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
    simp
  map_add' z w := by
    show (((z + w).re : ℤ) : F) + (((z + w).im : ℤ) : F) * f =
      ((z.re : F) + (z.im : F) * f) + ((w.re : F) + (w.im : F) * f)
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

lemma leadE_hom_apply {F : Type*} [CommRing F] (f : F) (hf : f * f = -1 - f) (z : leadE_Eis) :
    leadE_hom f hf z = z.re + z.im * f := rfl

lemma leadE_hom_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1 - f) (z : leadE_Eis) :
    leadE_hom f hf (star z) = z.re + z.im * (-1 - f) := by
  rw [leadE_hom_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  push_cast
  ring

lemma leadE_hom_intCast {F : Type*} [CommRing F] (f : F) (hf : f * f = -1 - f) (n : ℤ) :
    leadE_hom f hf (n : leadE_Eis) = (n : F) :=
  map_intCast _ n

lemma leadE_hom_mul_star {F : Type*} [CommRing F] (f : F) (hf : f * f = -1 - f) (z : leadE_Eis) :
    leadE_hom f hf z * leadE_hom f hf (star z) = ((leadE_nm z : ℤ) : F) := by
  rw [← map_mul, leadE_mul_star, leadE_hom_intCast]

def leadE_IsRoot {F : Type*} [Field F] (f : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = f ∨ t = -1 - f

lemma leadE_isRoot_zero {F : Type*} [Field F] (f : F) : leadE_IsRoot f 0 := Or.inl rfl

lemma leadE_isRoot_of_pow_three {F : Type*} [Field F] {f : F} (hf : f * f = -1 - f) {t : F}
    (ht : t ^ 3 = 1) : leadE_IsRoot f t := by
  have h : (t - 1) * (t - f) * (t - (-1 - f)) = 0 := by
    linear_combination ht - (t - 1) * hf
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h)))

lemma leadE_isRoot_of {F : Type*} [Field F] {f : F} (hf : f * f = -1 - f) {t : F}
    (ht : t = 0 ∨ t ^ 3 = 1) : leadE_IsRoot f t := by
  rcases ht with rfl | ht
  · exact leadE_isRoot_zero f
  · exact leadE_isRoot_of_pow_three hf ht

noncomputable def leadE_lift {F : Type*} [Field F] (f : F) (t : F) : leadE_Eis := by
  classical
  exact if t = 1 then 1 else if t = f then ⟨0, 1⟩ else if t = -1 - f then ⟨-1, -1⟩ else 0

section lift

variable {F : Type*} [Field F] {f : F}

lemma leadE_f_ne_one (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) : f ≠ 1 := by
  rintro rfl
  apply h3
  linear_combination hf

lemma leadE_f_ne_zero (hf : f * f = -1 - f) : f ≠ 0 := by
  rintro rfl
  have h : (1 : F) = 0 := by linear_combination hf
  exact one_ne_zero h

lemma leadE_f2_ne_one (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) : -1 - f ≠ 1 := by
  intro h
  apply h3
  have h2 : f = -2 := by linear_combination -h
  rw [h2] at hf
  linear_combination hf

lemma leadE_f2_ne_zero (hf : f * f = -1 - f) : -1 - f ≠ 0 := by
  intro h
  have h2 : f = -1 := by linear_combination -h
  rw [h2] at hf
  have h1 : (1 : F) = 0 := by linear_combination hf
  exact one_ne_zero h1

lemma leadE_f2_ne_f (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) : -1 - f ≠ f := by
  intro h
  apply h3
  linear_combination (4 : F) * hf + (2 * f + 1) * h

lemma leadE_f_mul_f2 (hf : f * f = -1 - f) : f * (-1 - f) = 1 := by
  linear_combination -hf

lemma leadE_f2_mul_f (hf : f * f = -1 - f) : (-1 - f) * f = 1 := by
  linear_combination -hf

lemma leadE_f2_mul_f2 (hf : f * f = -1 - f) : (-1 - f) * (-1 - f) = f := by
  linear_combination hf

lemma leadE_lift_one : leadE_lift f 1 = 1 := by
  unfold leadE_lift
  rw [if_pos rfl]

lemma leadE_lift_f (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) : leadE_lift f f = ⟨0, 1⟩ := by
  unfold leadE_lift
  rw [if_neg (leadE_f_ne_one hf h3), if_pos rfl]

lemma leadE_lift_f2 (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) :
    leadE_lift f (-1 - f) = ⟨-1, -1⟩ := by
  unfold leadE_lift
  rw [if_neg (leadE_f2_ne_one hf h3), if_neg (leadE_f2_ne_f hf h3), if_pos rfl]

lemma leadE_lift_zero (hf : f * f = -1 - f) : leadE_lift f 0 = 0 := by
  unfold leadE_lift
  rw [if_neg zero_ne_one, if_neg (fun h ↦ leadE_f_ne_zero hf h.symm),
    if_neg (fun h ↦ leadE_f2_ne_zero hf h.symm)]

lemma leadE_lift_mul (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) {s t : F} (hs : leadE_IsRoot f s)
    (ht : leadE_IsRoot f t) : leadE_lift f (s * t) = leadE_lift f s * leadE_lift f t := by
  have e0 := leadE_lift_zero hf
  have e1 := leadE_lift_one (f := f)
  have e2 := leadE_lift_f hf h3
  have e3 := leadE_lift_f2 hf h3
  have m1 := leadE_f_mul_f2 hf
  have m2 := leadE_f2_mul_f hf
  have m3 := leadE_f2_mul_f2 hf
  rcases hs with hs | hs | hs | hs <;> rcases ht with ht | ht | ht | ht <;> rw [hs, ht] <;>
    simp only [mul_zero, zero_mul, mul_one, one_mul, hf, m1, m2, m3, e0, e1, e2, e3] <;> decide

lemma leadE_hom_lift (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) {t : F} (ht : leadE_IsRoot f t) :
    leadE_hom f hf (leadE_lift f t) = t := by
  rcases ht with rfl | rfl | rfl | rfl
  · rw [leadE_lift_zero hf, map_zero]
  · rw [leadE_lift_one, map_one]
  · rw [leadE_lift_f hf h3, leadE_hom_apply]
    simp
  · rw [leadE_lift_f2 hf h3, leadE_hom_apply]
    push_cast
    ring

lemma leadE_lift_cases (f t : F) :
    leadE_lift f t = 0 ∨ leadE_lift f t = 1 ∨ leadE_lift f t = ⟨0, 1⟩ ∨
      leadE_lift f t = ⟨-1, -1⟩ := by
  unfold leadE_lift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl

lemma leadE_lift_mul_star (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) {t : F} (ht : t ^ 3 = 1) :
    leadE_lift f t * star (leadE_lift f t) = 1 := by
  rcases leadE_isRoot_of_pow_three hf ht with rfl | rfl | rfl | rfl
  · rw [zero_pow (by norm_num)] at ht
    exact absurd ht zero_ne_one
  · rw [leadE_lift_one]
    decide
  · rw [leadE_lift_f hf h3]
    decide
  · rw [leadE_lift_f2 hf h3]
    decide

lemma leadE_lift_hom (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) {u : leadE_Eis}
    (hu : u = 0 ∨ u = 1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) :
    leadE_lift f (leadE_hom f hf u) = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · rw [map_zero, leadE_lift_zero hf]
  · rw [map_one, leadE_lift_one]
  · have e : leadE_hom f hf ⟨0, 1⟩ = f := by
      rw [leadE_hom_apply]
      simp
    rw [e, leadE_lift_f hf h3]
  · have e : leadE_hom f hf ⟨-1, -1⟩ = -1 - f := by
      rw [leadE_hom_apply]
      push_cast
      ring
    rw [e, leadE_lift_f2 hf h3]

lemma leadE_lift_star_of_mul_eq_one (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : s ^ 3 = 1) (ht : t ^ 3 = 1) (hst : s * t = 1) :
    leadE_lift f s = star (leadE_lift f t) := by
  have h1 := leadE_lift_mul hf h3 (leadE_isRoot_of_pow_three hf hs)
    (leadE_isRoot_of_pow_three hf ht)
  rw [hst, leadE_lift_one] at h1
  have h4 := leadE_lift_mul_star hf h3 ht
  have h5 : leadE_lift f s = leadE_lift f s * (leadE_lift f t * star (leadE_lift f t)) := by
    rw [h4, mul_one]
  rw [h5, ← mul_assoc, ← h1, one_mul]

end lift

lemma leadE_three_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp h'
  omega

lemma leadE_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h'
  omega

lemma leadE_seven_le (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : 7 ≤ p := by
  have h := (Fact.out : p.Prime)
  have h2 := h.two_le
  by_contra hlt
  have h4 : p = 4 := by omega
  rw [h4] at h
  exact absurd h (by norm_num)

lemma leadE_isRoot_pow (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {f : ZMod p}
    (hf : f * f = -1 - f) (x : ZMod p) : leadE_IsRoot f (x ^ ((p - 1) / 3)) := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  apply leadE_isRoot_of hf
  by_cases hx : x = 0
  · left
    rw [hx, zero_pow (by omega)]
  · right
    rw [← pow_mul]
    have e : (p - 1) / 3 * 3 = p - 1 := by omega
    rw [e]
    exact ZMod.pow_card_sub_one_eq_one hx

noncomputable def leadE_chi (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (f : ZMod p)
    (hf : f * f = -1 - f) : MulChar (ZMod p) leadE_Eis where
  toFun x := leadE_lift f (x ^ ((p - 1) / 3))
  map_one' := by
    rw [one_pow]
    exact leadE_lift_one
  map_mul' x y := by
    rw [mul_pow]
    exact leadE_lift_mul hf (leadE_three_ne_zero p hp) (leadE_isRoot_pow p hp hf x)
      (leadE_isRoot_pow p hp hf y)
  map_nonunit' x hx := by
    have hx0 : x = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hx
    have hp7 : 7 ≤ p := leadE_seven_le p hp
    show leadE_lift f (x ^ ((p - 1) / 3)) = 0
    rw [hx0, zero_pow (by omega), leadE_lift_zero hf]

section chi

variable (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (f : ZMod p) (hf : f * f = -1 - f)

lemma leadE_chi_apply (x : ZMod p) :
    leadE_chi p hp f hf x = leadE_lift f (x ^ ((p - 1) / 3)) := rfl

lemma leadE_hom_chi (x : ZMod p) :
    leadE_hom f hf (leadE_chi p hp f hf x) = x ^ ((p - 1) / 3) := by
  rw [leadE_chi_apply]
  exact leadE_hom_lift hf (leadE_three_ne_zero p hp) (leadE_isRoot_pow p hp hf x)

lemma leadE_chi_cases (x : ZMod p) :
    leadE_chi p hp f hf x = 0 ∨ leadE_chi p hp f hf x = 1 ∨ leadE_chi p hp f hf x = ⟨0, 1⟩ ∨
      leadE_chi p hp f hf x = ⟨-1, -1⟩ :=
  leadE_lift_cases f _

lemma leadE_chi_mul_star {x : ZMod p} (hx : x ≠ 0) :
    leadE_chi p hp f hf x * star (leadE_chi p hp f hf x) = 1 := by
  rw [leadE_chi_apply]
  apply leadE_lift_mul_star hf (leadE_three_ne_zero p hp)
  rw [← pow_mul]
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  have e : (p - 1) / 3 * 3 = p - 1 := by omega
  rw [e]
  exact ZMod.pow_card_sub_one_eq_one hx

lemma leadE_chi_pow_three_apply {x : ZMod p} (hx : x ≠ 0) :
    leadE_chi p hp f hf x ^ 3 = 1 := by
  have h := leadE_chi_mul_star p hp f hf hx
  rcases leadE_chi_cases p hp f hf x with h0 | h0 | h0 | h0 <;> rw [h0] at h ⊢ <;>
    revert h <;> decide

lemma leadE_chi_sq_apply (x : ZMod p) :
    leadE_chi p hp f hf x ^ 2 = star (leadE_chi p hp f hf x) := by
  rcases leadE_chi_cases p hp f hf x with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

lemma leadE_chi_pow_three : leadE_chi p hp f hf ^ 3 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact leadE_chi_pow_three_apply p hp f hf a.ne_zero

lemma leadE_exists_pow_ne_one (hp : p % 3 = 1) :
    ∃ g : (ZMod p)ˣ, (∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) ∧ orderOf g = p - 1 ∧
      (g : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  refine ⟨g, hg, ho, ?_⟩
  intro h
  have h1 : g ^ ((p - 1) / 3) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [ho] at h2
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

lemma leadE_chi_ne_one : leadE_chi p hp f hf ≠ 1 := by
  intro h
  obtain ⟨g, -, -, hg⟩ := leadE_exists_pow_ne_one p hp
  apply hg
  have h1 : leadE_chi p hp f hf (g : ZMod p) = 1 := by
    rw [h]
    exact MulChar.one_apply g.isUnit
  have h2 := leadE_hom_chi p hp f hf (g : ZMod p)
  rw [h1, map_one] at h2
  exact h2.symm

lemma leadE_chi_inv : (leadE_chi p hp f hf)⁻¹ = leadE_chi p hp f hf ^ 2 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact leadE_chi_pow_three p hp f hf

lemma leadE_chi_sq_ne_one : leadE_chi p hp f hf ^ 2 ≠ 1 := by
  intro h
  apply leadE_chi_ne_one p hp f hf
  have h3 := leadE_chi_pow_three p hp f hf
  rw [pow_succ, h, one_mul] at h3
  exact h3

lemma leadE_chi_neg_one : leadE_chi p hp f hf (-1) = 1 := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [leadE_chi_apply]
  have e : (p - 1) / 3 = 2 * ((p - 1) / 6) := by omega
  rw [e, pow_mul, neg_one_sq, one_pow, leadE_lift_one]

lemma leadE_chi_inv_apply (x : ZMod p) :
    (leadE_chi p hp f hf)⁻¹ x = star (leadE_chi p hp f hf x) := by
  rw [leadE_chi_inv, MulChar.pow_apply' _ (by norm_num), leadE_chi_sq_apply]

end chi

lemma leadE_isPrimitiveRoot_omega : IsPrimitiveRoot (⟨0, 1⟩ : leadE_Eis) 3 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl0 hl3
  interval_cases l <;> decide

section jacobi

variable (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (f : ZMod p) (hf : f * f = -1 - f)

lemma leadE_hom_jacobiSum :
    leadE_hom f hf (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)) = 0 := by
  rw [← jacobiSum_ringHomComp]
  unfold jacobiSum
  simp only [MulChar.ringHomComp_apply, leadE_hom_chi]
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  exact leadE_sum_pow_mul_pow p _ (by omega)

lemma leadE_jacobiSum_inv :
    jacobiSum (leadE_chi p hp f hf)⁻¹ (leadE_chi p hp f hf)⁻¹ =
      star (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)) := by
  unfold jacobiSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [leadE_chi_inv_apply, leadE_chi_inv_apply, star_mul']

lemma leadE_jacobiSum_mul_star :
    jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf) *
      star (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)) = (p : leadE_Eis) := by
  have hinj : Function.Injective (algebraMap leadE_Eis (FractionRing leadE_Eis)) :=
    IsFractionRing.injective leadE_Eis (FractionRing leadE_Eis)
  have hchar : ringChar (FractionRing leadE_Eis) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    intro h
    have h0 : ((p : ℕ) : FractionRing leadE_Eis) = 0 := by
      rw [← h]
      exact ringChar.Nat.cast_ringChar
    have h1 : algebraMap leadE_Eis (FractionRing leadE_Eis) (p : leadE_Eis) = 0 := by
      rw [map_natCast]
      exact h0
    rw [map_eq_zero_iff _ hinj] at h1
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h1)
  have h1 : (leadE_chi p hp f hf).ringHomComp (algebraMap leadE_Eis (FractionRing leadE_Eis)) ≠
      1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadE_chi_ne_one p hp f hf)
  have h2 : (leadE_chi p hp f hf).ringHomComp (algebraMap leadE_Eis (FractionRing leadE_Eis)) *
      (leadE_chi p hp f hf).ringHomComp (algebraMap leadE_Eis (FractionRing leadE_Eis)) ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, ← pow_two]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (leadE_chi_sq_ne_one p hp f hf)
  have h3 := jacobiSum_mul_jacobiSum_inv hchar h1 h1 h2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card,
    ← map_mul, leadE_jacobiSum_inv] at h3
  apply hinj
  rw [h3, map_natCast]

lemma leadE_jacobiSum_mod_three :
    (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)).re % 3 = 2 ∧
      (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)).im % 3 = 0 := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by norm_num)
    (leadE_chi_pow_three p hp f hf) (leadE_chi_pow_three p hp f hf)
    (by rw [ZMod.card]; omega) leadE_isPrimitiveRoot_omega
  have e : ((⟨0, 1⟩ : leadE_Eis) - 1) ^ 2 = ⟨0, -3⟩ := by decide
  rw [hz, e]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  constructor <;> omega

end jacobi

lemma leadE_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] {u v : ℤ}
    (huv : u ^ 2 - u * v + v ^ 2 = p) {f : ZMod p} (hf : f * f = -1 - f)
    (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) {z : leadE_Eis} (hz : leadE_hom f hf z = 0) :
    (⟨u, v⟩ : leadE_Eis) ∣ z := by
  rw [leadE_hom_apply] at hz
  have h1 : ((z.re * (u - v) + z.im * v : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination ((u : ZMod p) - (v : ZMod p)) * hz +
      (-(z.im : ZMod p) * f) * hfu + (z.im : ZMod p) * (v : ZMod p) * hf
  have h2 : ((z.im * u - z.re * v : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (-(v : ZMod p)) * hz + (z.im : ZMod p) * hfu
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hπ0 : star (⟨u, v⟩ : leadE_Eis) ≠ 0 := by
    intro h0
    have h3 : leadE_nm (star (⟨u, v⟩ : leadE_Eis)) = 0 := by rw [h0, leadE_nm_zero]
    rw [leadE_nm_star, leadE_nm_mk, huv] at h3
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h3)
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hπ0
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    linear_combination hc - c * huv
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    linear_combination hd - d * huv

lemma leadE_im_ne_zero (p : ℕ) [Fact p.Prime] {u v : ℤ} (huv : u ^ 2 - u * v + v ^ 2 = p) :
    (v : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨c, rfl⟩ := h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have h1 : (p : ℤ) ∣ u ^ 2 := ⟨1 + u * c - p * c ^ 2, by linear_combination huv⟩
  obtain ⟨e, rfl⟩ := hpZ.dvd_of_dvd_pow h1
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have h2 : (p : ℤ) * (e ^ 2 - e * c + c ^ 2) = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination huv
  have h3 : (p : ℤ) ∣ 1 := Dvd.intro _ h2
  exact hpZ.not_dvd_one h3

lemma leadE_re_ne_zero (p : ℕ) [Fact p.Prime] {u v : ℤ} (huv : u ^ 2 - u * v + v ^ 2 = p) :
    (u : ZMod p) ≠ 0 :=
  leadE_im_ne_zero p (u := v) (v := u) (by linarith)

lemma leadE_form_eq_zero {p : ℕ} {u v : ℤ} (huv : u ^ 2 - u * v + v ^ 2 = p) :
    (u : ZMod p) ^ 2 - (u : ZMod p) * (v : ZMod p) + (v : ZMod p) ^ 2 = 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : ZMod p)) huv
  push_cast at h
  rw [h, ZMod.natCast_self]

lemma leadE_exists_f (p : ℕ) [Fact p.Prime] {u v : ℤ} (huv : u ^ 2 - u * v + v ^ 2 = p) :
    ∃ f : ZMod p, f * f = -1 - f ∧ (u : ZMod p) + (v : ZMod p) * f = 0 := by
  have hv0 : (v : ZMod p) ≠ 0 := leadE_im_ne_zero p huv
  have h0 := leadE_form_eq_zero huv
  have hfv : (v : ZMod p) * (-(u : ZMod p) * (v : ZMod p)⁻¹) = -(u : ZMod p) := by
    field_simp
  refine ⟨-(u : ZMod p) * (v : ZMod p)⁻¹, ?_, by rw [hfv]; ring⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hv0)
  linear_combination (-(u : ZMod p) + (v : ZMod p) +
    (v : ZMod p) * (-(u : ZMod p) * (v : ZMod p)⁻¹)) * hfv + h0

theorem leadE_jacobiSum (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {u v : ℤ} (hu : u % 3 = 1)
    (hv : v % 3 = 0) (huv : u ^ 2 - u * v + v ^ 2 = p) (f : ZMod p) (hf : f * f = -1 - f)
    (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) :
    jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf) = -⟨u, v⟩ := by
  obtain ⟨w, hw⟩ := leadE_dvd_of_hom_eq_zero p huv hf hfu (leadE_hom_jacobiSum p hp f hf)
  have hnorm := leadE_jacobiSum_mul_star p hp f hf
  obtain ⟨hre, him⟩ := leadE_jacobiSum_mod_three p hp f hf
  have hπ : (⟨u, v⟩ : leadE_Eis) * star (⟨u, v⟩ : leadE_Eis) = (p : leadE_Eis) := by
    rw [leadE_mul_star, leadE_nm_mk, huv]
    exact Int.cast_natCast p
  have hp0 : (p : leadE_Eis) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hw1 : w * star w = 1 := by
    apply mul_left_cancel₀ hp0
    rw [hw, star_mul'] at hnorm
    rw [mul_one]
    nth_rewrite 1 [← hπ]
    linear_combination hnorm
  have hu1 : IsUnit w := (leadE_nm_eq_one_iff w).mp (by
    have h := leadE_mul_star w
    rw [hw1] at h
    have h2 := congrArg QuadraticAlgebra.re h
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.re_intCast] at h2
    exact_mod_cast h2.symm)
  have hassoc : Associated (⟨u, v⟩ : leadE_Eis)
      (-jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)) :=
    ⟨-hu1.unit, by
      rw [Units.val_neg, IsUnit.unit_spec, hw]
      ring⟩
  have heq := leadE_eq_of_associated hassoc hu hv
    (by rw [QuadraticAlgebra.re_neg]; omega) (by rw [QuadraticAlgebra.im_neg]; omega)
  rw [heq, neg_neg]

theorem leadE_nonsingular_iff (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (b : ℤ) (hb : (b : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 + (b : ZMod p) := by
  have e1 : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e6 : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = (b : ZMod p) := rfl
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h4⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h4
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (3 : ZMod p) * x ^ 2 = 0 := by linear_combination -h1
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp this).resolve_left h3)
    apply hb
    rw [hx, hy] at h
    linear_combination -h

theorem leadE_card_point_eq (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (b : ℤ) (hb : (b : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (b : ZMod p)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    intro h
    apply h2
    have h' := ringChar.Nat.cast_ringChar (R := ZMod p)
    rw [h] at h'
    exact_mod_cast h'
  have e : ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (b : ZMod p)} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => leadE_nonsingular_iff p h2 h3 b hb xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 + (b : ZMod p) then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 + (b : ZMod p)) + 1 := fun x =>
    leadE_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

lemma leadE_cube_bijective (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p ↦ x ^ 3) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hinv : ∀ x : ZMod p, (x ^ 3) ^ ((2 * p - 1) / 3) = x := by
    intro x
    rw [← pow_mul]
    have e : 3 * ((2 * p - 1) / 3) = (p - 1) * 2 + 1 := by omega
    rw [e]
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega)]
    · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hinj : Function.Injective (fun x : ZMod p ↦ x ^ 3) := by
    intro x y hxy
    simp only at hxy
    rw [← hinv x, ← hinv y, hxy]
  exact Finite.injective_iff_bijective.mp hinj

theorem leadE_trace_inert (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (hp2 : p ≠ 2) (b : ℤ)
    (hb : (b : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have h4 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp h'
    omega
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  rw [leadE_card_point_eq p h2 h3 b hb]
  have hs1 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (b : ZMod p)) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t + (b : ZMod p)) :=
    (leadE_cube_bijective p hp).sum_comp (fun t ↦ quadraticChar (ZMod p) (t + (b : ZMod p)))
  have hs2 : ∑ t : ZMod p, quadraticChar (ZMod p) (t + (b : ZMod p)) =
      ∑ t : ZMod p, quadraticChar (ZMod p) t :=
    Equiv.sum_comp (Equiv.addRight (b : ZMod p)) (fun t ↦ quadraticChar (ZMod p) t)
  rw [hs1, hs2, quadraticChar_sum_zero hF, add_zero]

lemma leadE_sum_comp_eq {F : Type*} [Fintype F] [DecidableEq F] (e : F → F)
    (G : F → leadE_Eis) :
    ∑ x : F, G (e x) = ∑ t : F, (∑ x : F, (if e x = t then (1 : leadE_Eis) else 0)) * G t := by
  have h1 : ∀ t : F, (∑ x : F, (if e x = t then (1 : leadE_Eis) else 0)) * G t =
      ∑ x : F, (if e x = t then G t else 0) := by
    intro t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun t _ ↦ h1 t), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

section count

variable (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (f : ZMod p) (hf : f * f = -1 - f)

lemma leadE_exists_cube (hp : p % 3 = 1) {t : ZMod p} (ht : t ≠ 0) (h1 : t ^ ((p - 1) / 3) = 1) :
    ∃ x : ZMod p, x ^ 3 = t := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  obtain ⟨g, hg, ho, -⟩ := leadE_exists_pow_ne_one p hp
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 t ht))
  have h2 : g ^ (k * (((p - 1) / 3 : ℕ) : ℤ)) = 1 := by
    rw [zpow_mul, hk, zpow_natCast]
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact h1
  have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
  rw [ho] at h3
  have e : ((p - 1 : ℕ) : ℤ) = 3 * (((p - 1) / 3 : ℕ) : ℤ) := by
    have : p - 1 = 3 * ((p - 1) / 3) := by omega
    exact_mod_cast this
  rw [e] at h3
  have he0 : (((p - 1) / 3 : ℕ) : ℤ) ≠ 0 := by
    have : (p - 1) / 3 ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨j, rfl⟩ := Int.dvd_of_mul_dvd_mul_right he0 h3
  refine ⟨((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
  have h4 : (g ^ j) ^ 3 = Units.mk0 t ht := by
    rw [← hk, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have h5 := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) h4
  simpa using h5

lemma leadE_card_cube (t : ZMod p) :
    ∑ x : ZMod p, (if x ^ 3 = t then (1 : leadE_Eis) else 0) =
      1 + leadE_chi p hp f hf t + leadE_chi p hp f hf t ^ 2 := by
  have h3 : (3 : ZMod p) ≠ 0 := leadE_three_ne_zero p hp
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  rw [Finset.sum_boole]
  by_cases ht : t = 0
  · have hfil : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = t)) = {0} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton, ht]
      constructor
      · rintro ⟨-, h⟩
        exact pow_eq_zero_iff (by norm_num) |>.mp h
      · rintro rfl
        exact ⟨Finset.mem_univ _, by norm_num⟩
    rw [hfil, Finset.card_singleton, ht, (leadE_chi p hp f hf).map_zero]
    norm_num
  by_cases hc : ∃ x₀ : ZMod p, x₀ ^ 3 = t
  · obtain ⟨x₀, hx₀⟩ := hc
    have hx0 : x₀ ≠ 0 := by
      rintro rfl
      apply ht
      rw [← hx₀]
      norm_num
    have hfil : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = t)) =
        {x₀, f * x₀, (-1 - f) * x₀} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have h1 : (x * x₀⁻¹) ^ 3 = 1 := by
          rw [mul_pow, h, ← hx₀, ← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        have hx : x = (x * x₀⁻¹) * x₀ := by
          rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
        rcases leadE_isRoot_of_pow_three hf h1 with h0 | h0 | h0 | h0
        · exfalso
          rw [h0, zero_pow (by norm_num)] at h1
          exact zero_ne_one h1
        · left
          rw [hx, h0, one_mul]
        · right; left
          rw [hx, h0]
        · right; right
          rw [hx, h0]
      · rintro (rfl | rfl | rfl)
        · exact ⟨Finset.mem_univ _, hx₀⟩
        · refine ⟨Finset.mem_univ _, ?_⟩
          rw [mul_pow, hx₀]
          have : f ^ 3 = 1 := by linear_combination (f - 1) * hf
          rw [this, one_mul]
        · refine ⟨Finset.mem_univ _, ?_⟩
          rw [mul_pow, hx₀]
          have : (-1 - f) ^ 3 = 1 := by linear_combination (-f - 2) * hf
          rw [this, one_mul]
    have hcard : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = t)).card = 3 := by
      rw [hfil]
      apply Finset.card_eq_three.mpr
      refine ⟨x₀, f * x₀, (-1 - f) * x₀, ?_, ?_, ?_, rfl⟩
      · intro h
        apply leadE_f_ne_one hf h3
        apply mul_right_cancel₀ hx0
        rw [one_mul]
        exact h.symm
      · intro h
        apply leadE_f2_ne_one hf h3
        apply mul_right_cancel₀ hx0
        rw [one_mul]
        exact h.symm
      · intro h
        apply leadE_f2_ne_f hf h3
        exact (mul_right_cancel₀ hx0 h).symm
    have hchi : leadE_chi p hp f hf t = 1 := by
      rw [← hx₀, map_pow]
      exact leadE_chi_pow_three_apply p hp f hf hx0
    rw [hcard, hchi]
    norm_num
  · have hfil : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = t)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [Finset.mem_filter] at hx
      exact hc ⟨x, hx.2⟩
    have hne1 : leadE_chi p hp f hf t ≠ 1 := by
      intro h
      apply hc
      apply leadE_exists_cube p hp ht
      have h2 := leadE_hom_chi p hp f hf t
      rw [h, map_one] at h2
      exact h2.symm
    have hne0 : leadE_chi p hp f hf t ≠ 0 := by
      intro h
      have h2 := leadE_chi_mul_star p hp f hf ht
      rw [h, zero_mul] at h2
      exact zero_ne_one h2
    rw [hfil, Finset.card_empty]
    rcases leadE_chi_cases p hp f hf t with h0 | h0 | h0 | h0
    · exact absurd h0 hne0
    · exact absurd h0 hne1
    · rw [h0]
      decide
    · rw [h0]
      decide

end count

noncomputable def leadE_phi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) leadE_Eis :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom leadE_Eis)

lemma leadE_phi_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    leadE_phi p x = ((quadraticChar (ZMod p) x : ℤ) : leadE_Eis) := by
  rw [leadE_phi, MulChar.ringHomComp_apply]
  rfl

lemma leadE_card_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    ∑ x : ZMod p, (if x ^ 2 = t then (1 : leadE_Eis) else 0) = 1 + leadE_phi p t := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have h := leadE_sum_ite_sq_eq hF t
  have h' := congrArg (fun n : ℤ ↦ (n : leadE_Eis)) h
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_add] at h'
  rw [h', leadE_phi_apply]
  ring

lemma leadE_sum_phi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ x : ZMod p, leadE_phi p x = 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have h := quadraticChar_sum_zero hF
  have h' := congrArg (fun n : ℤ ↦ (n : leadE_Eis)) h
  simp only [Int.cast_sum, Int.cast_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun x _ ↦ leadE_phi_apply p x

lemma leadE_jacobiSum_phi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ψ : MulChar (ZMod p) leadE_Eis)
    (hψ : ψ ≠ 1) : jacobiSum ψ (leadE_phi p) = ψ 4 * jacobiSum ψ ψ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have e1 : ψ 4 * jacobiSum ψ ψ = ∑ x : ZMod p, ψ (1 - (2 * x - 1) ^ 2) := by
    unfold jacobiSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  have e2 : ∑ x : ZMod p, ψ (1 - (2 * x - 1) ^ 2) = ∑ u : ZMod p, ψ (1 - u ^ 2) :=
    Equiv.sum_comp ((Equiv.mulLeft₀ (2 : ZMod p) h2).trans (Equiv.subRight 1))
      (fun u ↦ ψ (1 - u ^ 2))
  have e3 : ∑ u : ZMod p, ψ (1 - u ^ 2) =
      ∑ t : ZMod p, (∑ x : ZMod p, (if x ^ 2 = t then (1 : leadE_Eis) else 0)) * ψ (1 - t) :=
    leadE_sum_comp_eq (fun u ↦ u ^ 2) (fun t ↦ ψ (1 - t))
  have e4 : ∑ t : ZMod p, ψ (1 - t) = 0 := by
    have h := Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (fun t ↦ ψ t)
    simp only [Equiv.subLeft_apply] at h
    rw [h]
    exact MulChar.sum_eq_zero_of_ne_one hψ
  rw [e1, e2, e3, Finset.sum_congr rfl (fun t _ ↦ by rw [leadE_card_sq p hp2 t])]
  simp only [add_mul, one_mul]
  rw [Finset.sum_add_distrib, e4, zero_add, jacobiSum_comm]
  rfl

lemma leadE_sum_shift (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) leadE_Eis) {b : ZMod p}
    (hb : b ≠ 0) :
    ∑ t : ZMod p, ψ t * leadE_phi p (t + b) = ψ (-b) * leadE_phi p b * jacobiSum ψ (leadE_phi p) := by
  have h : ∑ s : ZMod p, ψ (-b * s) * leadE_phi p (-b * s + b) =
      ∑ t : ZMod p, ψ t * leadE_phi p (t + b) :=
    Equiv.sum_comp (Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb))
      (fun t ↦ ψ t * leadE_phi p (t + b))
  rw [← h]
  unfold jacobiSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have e : -b * s + b = b * (1 - s) := by ring
  rw [e, map_mul, map_mul]
  ring

theorem leadE_sum_phi_cube (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (b : ZMod p) (hb : b ≠ 0)
    {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0) (huv : u ^ 2 - u * v + v ^ 2 = p) (f : ZMod p)
    (hf : f * f = -1 - f) (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) :
    ∑ x : ZMod p, leadE_phi p (x ^ 3 + b) =
      -(leadE_phi p b * leadE_chi p hp f hf (4 * b) * ⟨u, v⟩ +
        star (leadE_phi p b * leadE_chi p hp f hf (4 * b) * ⟨u, v⟩)) := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  have hp2 : p ≠ 2 := by omega
  have hJ := leadE_jacobiSum p hp hu hv huv f hf hfu
  have hχ1 := leadE_chi_ne_one p hp f hf
  have hχ2 := leadE_chi_sq_ne_one p hp f hf
  have e1 : ∑ x : ZMod p, leadE_phi p (x ^ 3 + b) =
      ∑ t : ZMod p, (∑ x : ZMod p, (if x ^ 3 = t then (1 : leadE_Eis) else 0)) *
        leadE_phi p (t + b) :=
    leadE_sum_comp_eq (fun x ↦ x ^ 3) (fun t ↦ leadE_phi p (t + b))
  have e2 : ∑ t : ZMod p, leadE_phi p (t + b) = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight b) (fun t ↦ leadE_phi p t)
    simp only [Equiv.coe_addRight] at h
    rw [h]
    exact leadE_sum_phi p hp2
  have e3 : ∀ t : ZMod p, leadE_chi p hp f hf t ^ 2 = (leadE_chi p hp f hf ^ 2) t :=
    fun t ↦ (MulChar.pow_apply' _ (by norm_num) t).symm
  rw [e1, Finset.sum_congr rfl (fun t _ ↦ by rw [leadE_card_cube p hp f hf t, e3 t])]
  simp only [add_mul, one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e2, zero_add,
    leadE_sum_shift p _ hb, leadE_sum_shift p _ hb, leadE_jacobiSum_phi p hp2 _ hχ1,
    leadE_jacobiSum_phi p hp2 _ hχ2]
  have hJ2 : jacobiSum (leadE_chi p hp f hf ^ 2) (leadE_chi p hp f hf ^ 2) =
      star (jacobiSum (leadE_chi p hp f hf) (leadE_chi p hp f hf)) := by
    rw [← leadE_chi_inv, leadE_jacobiSum_inv]
  rw [hJ2, hJ]
  have hneg : leadE_chi p hp f hf (-b) = leadE_chi p hp f hf b := by
    have e : -b = (-1 : ZMod p) * b := by ring
    rw [e, map_mul, leadE_chi_neg_one, one_mul]
  have h4b : leadE_chi p hp f hf (4 * b) = leadE_chi p hp f hf b * leadE_chi p hp f hf 4 := by
    rw [mul_comm, map_mul]
  have hsq : ∀ t : ZMod p, (leadE_chi p hp f hf ^ 2) t = star (leadE_chi p hp f hf t) := by
    intro t
    rw [MulChar.pow_apply' _ (by norm_num), leadE_chi_sq_apply]
  have hphi : star (leadE_phi p b) = leadE_phi p b := by
    rw [leadE_phi_apply, star_intCast]
  rw [hsq, hsq, hneg, h4b]
  simp only [star_mul', star_neg, hphi]
  ring

theorem leadE_trace_chi (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (b : ℤ)
    (hb : (b : ZMod p) ≠ 0) {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0)
    (huv : u ^ 2 - u * v + v ^ 2 = p) (f : ZMod p) (hf : f * f = -1 - f)
    (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * (leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p)) * ⟨u, v⟩).re -
        (leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p)) * ⟨u, v⟩).im := by
  have h2 : (2 : ZMod p) ≠ 0 := leadE_two_ne_zero p hp
  have h3 : (3 : ZMod p) ≠ 0 := leadE_three_ne_zero p hp
  rw [leadE_card_point_eq p h2 h3 b hb]
  have hsum := leadE_sum_phi_cube p hp (b : ZMod p) hb hu hv huv f hf hfu
  generalize leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p)) * ⟨u, v⟩ = z
    at hsum ⊢
  have hcast : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (b : ZMod p)) : ℤ) : leadE_Eis) =
      ((-(2 * z.re - z.im) : ℤ) : leadE_Eis) := by
    rw [Int.cast_sum]
    have e : ∑ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 + (b : ZMod p)) : ℤ) : leadE_Eis) =
        ∑ x : ZMod p, leadE_phi p (x ^ 3 + (b : ZMod p)) :=
      Finset.sum_congr rfl fun x _ ↦ (leadE_phi_apply p _).symm
    rw [e, hsum]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.re_star,
        QuadraticAlgebra.re_intCast, Int.cast_id]
      ring
    · simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_add, QuadraticAlgebra.im_star,
        QuadraticAlgebra.im_intCast]
      ring
  have hint := Int.cast_injective (α := leadE_Eis) hcast
  rw [hint]
  ring

lemma leadE_nm_sub_le {a b : leadE_Eis} (ha : leadE_nm a = 1) (hb : leadE_nm b = 1) :
    leadE_nm (a - b) ≤ 4 := by
  have h := leadE_nm_nonneg (a + b)
  unfold leadE_nm at *
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add] at *
  nlinarith

theorem leadE_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (b : ℤ)
    (hb : (b : ZMod p) ≠ 0) (u v : ℤ) (hu : u % 3 = 1) (hv : v % 3 = 0)
    (huv : u ^ 2 - u * v + v ^ 2 = p) (x y : ℤ) (hxy : x ^ 2 - x * y + y ^ 2 = 1)
    (hres : ((x * v - y * u : ℤ) : ZMod p) * ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) =
      (v : ZMod p)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      2 * (x * u - y * v) - (x * v + y * u - y * v) := by
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  have h2 : (2 : ZMod p) ≠ 0 := leadE_two_ne_zero p hp
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hres' : ((x : ZMod p) * (v : ZMod p) - (y : ZMod p) * (u : ZMod p)) *
      ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) = (v : ZMod p) := by
    have h := hres
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul] at h
    exact h
  obtain ⟨f, hf, hfu⟩ := leadE_exists_f p huv
  have hv0 : (v : ZMod p) ≠ 0 := leadE_im_ne_zero p huv
  have h4b : ((4 * b : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) hb
  have hpow0 : ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) ≠ 0 := pow_ne_zero _ h4b
  rw [leadE_trace_chi p hp b hb hu hv huv f hf hfu]
  have hunit : (⟨x, y⟩ : leadE_Eis) =
      leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p)) := by
    have him1 : leadE_hom f hf ⟨x, y⟩ * ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) = 1 := by
      have e : leadE_hom f hf ⟨x, y⟩ = (x : ZMod p) + (y : ZMod p) * f := rfl
      rw [e]
      apply mul_left_cancel₀ hv0
      linear_combination hres' + (y : ZMod p) * ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) * hfu
    have him2 : leadE_hom f hf (leadE_phi p (b : ZMod p) *
        leadE_chi p hp f hf (4 * (b : ZMod p))) * ((4 * b : ℤ) : ZMod p) ^ ((p - 1) / 6) = 1 := by
      rw [map_mul, leadE_hom_chi, leadE_phi_apply, leadE_hom_intCast,
        quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
      have e4 : (4 : ZMod p) ^ (p / 2) = 1 := by
        have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
        rw [h4, ← pow_mul]
        have e : 2 * (p / 2) = p - 1 := by omega
        rw [e]
        exact ZMod.pow_card_sub_one_eq_one h2
      have eb : (b : ZMod p) ^ (p / 2) = ((4 * b : ℤ) : ZMod p) ^ (p / 2) := by
        push_cast
        rw [mul_pow, e4, one_mul]
      rw [eb]
      push_cast
      rw [← pow_add, ← pow_add]
      have e : p / 2 + (p - 1) / 3 + (p - 1) / 6 = p - 1 := by omega
      rw [e]
      have h4b' : (4 * (b : ZMod p)) ≠ 0 := by
        have := h4b
        push_cast at this
        exact this
      exact ZMod.pow_card_sub_one_eq_one h4b'
    have himeq : leadE_hom f hf ((⟨x, y⟩ : leadE_Eis) -
        leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p))) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply mul_right_cancel₀ hpow0
      rw [him1, him2]
    obtain ⟨c, hc⟩ := leadE_dvd_of_hom_eq_zero p huv hf hfu himeq
    have hn1 : leadE_nm (⟨x, y⟩ : leadE_Eis) = 1 := by
      rw [leadE_nm_mk]
      exact hxy
    have hb0 : (b : ZMod p) ≠ 0 := hb
    have hn2 : leadE_nm (leadE_phi p (b : ZMod p) *
        leadE_chi p hp f hf (4 * (b : ZMod p))) = 1 := by
      rw [leadE_nm_mul, leadE_phi_apply, leadE_nm_intCast]
      have hq : (quadraticChar (ZMod p) (b : ZMod p)) ^ 2 = 1 := quadraticChar_sq_one hb0
      have h4b' : (4 * (b : ZMod p)) ≠ 0 := by
        have := h4b
        push_cast at this
        exact this
      have hchi := leadE_chi_mul_star p hp f hf h4b'
      rw [leadE_mul_star] at hchi
      have hchi' := congrArg QuadraticAlgebra.re hchi
      rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one, Int.cast_id] at hchi'
      rw [hq, hchi', mul_one]
    have hle := leadE_nm_sub_le hn1 hn2
    have hnn := leadE_nm_nonneg c
    have hn3 : leadE_nm ((⟨x, y⟩ : leadE_Eis) -
        leadE_phi p (b : ZMod p) * leadE_chi p hp f hf (4 * (b : ZMod p))) = (p : ℤ) * leadE_nm c := by
      rw [hc, leadE_nm_mul, leadE_nm_mk, huv]
    rw [hn3] at hle
    have hc0 : leadE_nm c = 0 := by
      by_contra hne
      have h1 : 1 ≤ leadE_nm c := by omega
      have h7 : (7 : ℤ) ≤ p := by exact_mod_cast hp7
      nlinarith
    rw [(leadE_nm_eq_zero_iff c).mp hc0, mul_zero] at hc
    exact sub_eq_zero.mp hc
  rw [← hunit]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

structure leadE_Cubic (d : ℤ) (c : leadE_Eis → leadE_Eis) : Prop where
  one : c 1 = 1
  mul : ∀ α β : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → β.re % 3 = 1 → β.im % 3 = 0 →
    c (α * β) = c α * c β
  conj : ∀ α : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → c (star α) = star (c α)
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    c ⟨u + M * k, v⟩ = c ⟨u, v⟩ ∧ c ⟨u, v + M * k⟩ = c ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ (p : ℤ) ∣ d → c (-(p : leadE_Eis)) = 1
  split : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ u v : ℤ, u % 3 = 1 → v % 3 = 0 →
    u ^ 2 - u * v + v ^ 2 = p → ¬ (p : ℤ) ∣ d →
      c ⟨u, v⟩ * star (c ⟨u, v⟩) = 1 ∧
      (((c ⟨u, v⟩).re * v - (c ⟨u, v⟩).im * u : ℤ) : ZMod p) =
        (v : ZMod p) * (d : ZMod p) ^ ((p - 1) / 3)

lemma leadE_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem leadE_cubic_one : leadE_Cubic 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, fun _ _ _ _ ↦ rfl, fun p hp _ u v _ _ _ _ ↦ ?_⟩
  refine ⟨by rw [star_one, one_mul], ?_⟩
  show (((1 : leadE_Eis).re * v - (1 : leadE_Eis).im * u : ℤ) : ZMod p) = _
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  simp

theorem leadE_cubic_neg_one : leadE_Cubic (-1) (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, fun _ _ _ _ ↦ rfl, fun p hp h1 u v _ _ _ _ ↦ ?_⟩
  refine ⟨by rw [star_one, one_mul], ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := leadE_seven_le p h1
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have e : (p - 1) / 3 = 2 * ((p - 1) / 6) := by omega
  show (((1 : leadE_Eis).re * v - (1 : leadE_Eis).im * u : ℤ) : ZMod p) = _
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, e, pow_mul]
  simp

theorem leadE_cubic_mul {a b : ℤ} {c₁ c₂ : leadE_Eis → leadE_Eis} (h₁ : leadE_Cubic a c₁)
    (h₂ : leadE_Cubic b c₂) : leadE_Cubic (a * b) (fun α ↦ c₁ α * c₂ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show c₁ 1 * c₂ 1 = 1
    rw [h₁.one, h₂.one, one_mul]
  · intro α β ha hb hc hd
    show c₁ (α * β) * c₂ (α * β) = c₁ α * c₂ α * (c₁ β * c₂ β)
    rw [h₁.mul α β ha hb hc hd, h₂.mul α β ha hb hc hd]
    ring
  · intro α ha hb
    show c₁ (star α) * c₂ (star α) = star (c₁ α * c₂ α)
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
    · show c₁ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ * c₂ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ =
        c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).1, ← e1, e2, (hp₂ u v _).1]
    · show c₁ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ * c₂ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ =
        c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩
      rw [e1, (hp₁ u v _).2, ← e1, e2, (hp₂ u v _).2]
  · intro p hp h2 hdvd
    show c₁ (-(p : leadE_Eis)) * c₂ (-(p : leadE_Eis)) = 1
    rw [h₁.inert p hp h2 (fun h ↦ hdvd (Dvd.dvd.mul_right h b)),
      h₂.inert p hp h2 (fun h ↦ hdvd (Dvd.dvd.mul_left h a)), one_mul]
  · intro p hp h1 u v hu hv huv hdvd
    obtain ⟨hu₁, hr₁⟩ := h₁.split p hp h1 u v hu hv huv (fun h ↦ hdvd (Dvd.dvd.mul_right h b))
    obtain ⟨hu₂, hr₂⟩ := h₂.split p hp h1 u v hu hv huv (fun h ↦ hdvd (Dvd.dvd.mul_left h a))
    have : Fact p.Prime := ⟨hp⟩
    have hv0 : (v : ZMod p) ≠ 0 := leadE_im_ne_zero p huv
    have h0 := leadE_form_eq_zero huv
    constructor
    · show c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩ * star (c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩) = 1
      rw [star_mul']
      linear_combination (c₂ ⟨u, v⟩ * star (c₂ ⟨u, v⟩)) * hu₁ + hu₂
    · show ((((c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩).re * v - (c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩).im * u : ℤ) : ZMod p)) =
        (v : ZMod p) * ((a * b : ℤ) : ZMod p) ^ ((p - 1) / 3)
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      push_cast at hr₁ hr₂ ⊢
      rw [mul_pow]
      apply mul_left_cancel₀ hv0
      linear_combination
        (((c₂ ⟨u, v⟩).re : ZMod p) * v - ((c₂ ⟨u, v⟩).im : ZMod p) * u) * hr₁ +
          (v : ZMod p) * (a : ZMod p) ^ ((p - 1) / 3) * hr₂ -
          (((c₁ ⟨u, v⟩).im : ZMod p) * ((c₂ ⟨u, v⟩).im : ZMod p)) * h0

section gauss

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

theorem leadE_gaussSum_pow_three (χ : MulChar (ZMod p) K) (hχ3 : χ ^ 3 = 1)
    (hχ1 : χ ≠ 1) (hneg : χ (-1) = 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (p : K) * jacobiSum χ χ ∧
      gaussSum χ ψ * gaussSum χ⁻¹ ψ = (p : K) := by
  have hinv : χ * χ = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hχ3, pow_succ, pow_two]
  have hχ2 : χ * χ ≠ 1 := by
    rw [hinv]
    intro h
    apply hχ1
    rw [← inv_inv χ, h, inv_one]
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) hχ2 ψ
  rw [hinv] at h1
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv2 := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg' : χ⁻¹ (-1) = 1 := by
    rw [MulChar.inv_apply', inv_neg_one, hneg]
  rw [hneg', one_mul] at hinv2
  rw [hinv2] at hprod
  refine ⟨?_, hprod⟩
  linear_combination (-(gaussSum χ ψ)) * h1 + jacobiSum χ χ * hprod

theorem leadE_gauss_one (hpq : p ≠ q) (hq : q % 3 = 1) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (hneg : χ (-1) = 1) (ψ : AddChar (ZMod p) K)
    (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * ((p : K) * jacobiSum χ χ) ^ ((q - 1) / 3) = 1 := by
  have hχq : χ ^ q = χ := by
    have e : q = 3 * (q / 3) + 1 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ3, one_pow, one_mul]
  have hfrob := leadE_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]
    exact leadE_natCast_ne_zero hpq) hχ1 hψ
  rw [← (leadE_gaussSum_pow_three χ hχ3 hχ1 hneg ψ hψ).1, ← pow_mul]
  have e : 3 * ((q - 1) / 3) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]
    congr 1
    have := (Fact.out : q.Prime).pos
    omega
  rw [e2] at hfrob
  linear_combination hfrob

theorem leadE_gauss_two (hpq : p ≠ q) (hq : q % 3 = 2) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (hneg : χ (-1) = 1) (ψ : AddChar (ZMod p) K)
    (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ) ^ ((q + 1) / 3) = χ ((q : ℕ) : ZMod p) * (p : K) := by
  have hχ2 : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ3
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 3 * (q / 3) + 2 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 2) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ3, one_pow, one_mul, hχ2]
  have hfrob := leadE_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  obtain ⟨h3, hprod⟩ := leadE_gaussSum_pow_three χ hχ3 hχ1 hneg ψ hψ
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (leadE_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  rw [← h3, ← pow_mul]
  have e : 3 * ((q + 1) / 3) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination (-(gaussSum χ ψ * gaussSum χ ψ ^ q)) * hab +
    (χ ((q : ℕ) : ZMod p) * gaussSum χ ψ) * hfrob + χ ((q : ℕ) : ZMod p) * hprod

end gauss

theorem leadE_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hpq : p ≠ q)
    {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0) (huv : u ^ 2 - u * v + v ^ 2 = p)
    (f : ZMod p) (hf : f * f = -1 - f) (hfu : (u : ZMod p) + (v : ZMod p) * f = 0)
    {K : Type*} [Field K] [CharP K q] (I : K) (hI : I * I = -1 - I) (h3 : (3 : K) ≠ 0)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    (q % 3 = 1 → leadE_hom I hI (leadE_chi p hp f hf ((q : ℕ) : ZMod p)) *
      (-(leadE_hom I hI ⟨u, v⟩ ^ 2 * leadE_hom I hI (star ⟨u, v⟩))) ^ ((q - 1) / 3) = 1) ∧
    (q % 3 = 2 → (-(leadE_hom I hI ⟨u, v⟩ ^ 2 * leadE_hom I hI (star ⟨u, v⟩))) ^ ((q + 1) / 3) =
      leadE_hom I hI (leadE_chi p hp f hf ((q : ℕ) : ZMod p)) *
        (leadE_hom I hI ⟨u, v⟩ * leadE_hom I hI (star ⟨u, v⟩))) := by
  have hχ3 : (leadE_chi p hp f hf).ringHomComp (leadE_hom I hI) ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, leadE_chi_pow_three, MulChar.ringHomComp_one]
  have hχ1 : (leadE_chi p hp f hf).ringHomComp (leadE_hom I hI) ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp (leadE_chi_ne_one p hp f hf)
    have h1 : ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI)) a = 1 := by
      rw [h]
      exact MulChar.one_apply a.isUnit
    rw [MulChar.ringHomComp_apply] at h1
    have hne0 : leadE_chi p hp f hf a ≠ 0 := by
      intro h0
      have h2 := leadE_chi_mul_star p hp f hf a.ne_zero
      rw [h0, zero_mul] at h2
      exact zero_ne_one h2
    rcases leadE_chi_cases p hp f hf a with h0 | h0 | h0 | h0
    · exact hne0 h0
    · exact ha h0
    · rw [h0, leadE_hom_apply] at h1
      apply leadE_f_ne_one hI h3
      simpa using h1
    · rw [h0, leadE_hom_apply] at h1
      apply leadE_f2_ne_one hI h3
      push_cast at h1
      linear_combination h1
  have hneg : ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI)) (-1) = 1 := by
    rw [MulChar.ringHomComp_apply, leadE_chi_neg_one, map_one]
  have hJ : jacobiSum ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI))
      ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI)) = -leadE_hom I hI ⟨u, v⟩ := by
    rw [jacobiSum_ringHomComp, leadE_jacobiSum p hp hu hv huv f hf hfu, map_neg]
  have hπ : (⟨u, v⟩ : leadE_Eis) * star (⟨u, v⟩ : leadE_Eis) = (p : leadE_Eis) := by
    rw [leadE_mul_star, leadE_nm_mk, huv]
    exact Int.cast_natCast p
  have hpK : (p : K) = leadE_hom I hI ⟨u, v⟩ * leadE_hom I hI (star ⟨u, v⟩) := by
    rw [← map_mul, hπ, map_natCast]
  have hpJ : (p : K) * jacobiSum ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI))
      ((leadE_chi p hp f hf).ringHomComp (leadE_hom I hI)) =
      -(leadE_hom I hI ⟨u, v⟩ ^ 2 * leadE_hom I hI (star ⟨u, v⟩)) := by
    rw [hJ, hpK]
    ring
  constructor
  · intro hq
    have h := leadE_gauss_one hpq hq _ hχ3 hχ1 hneg ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply] at h
    exact h
  · intro hq
    have h := leadE_gauss_two hpq hq _ hχ3 hχ1 hneg ψ hψ
    rw [hpJ, MulChar.ringHomComp_apply, hpK] at h
    exact h

def leadE_Lam (q : ℕ) {K : Type*} [CommRing K] (I : K) (hI : I * I = -1 - I) (α : leadE_Eis) :
    K :=
  if q % 3 = 1 then (leadE_hom I hI α * leadE_hom I hI (star α) ^ 2) ^ ((q - 1) / 3)
  else leadE_hom I hI α ^ ((q - 1) * ((q + 1) / 3))

lemma leadE_exp_two {q : ℕ} (hq : q % 3 = 2) : (q - 1) * ((q + 1) / 3) * 3 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
  have e2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  rw [e1, e2]
  ring

lemma leadE_mod_three {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) : q % 3 = 1 ∨ q % 3 = 2 := by
  have h : ¬ 3 ∣ q := fun h ↦ hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  omega

section basic

variable {q : ℕ} {K : Type*} [Field K] (I : K) (hI : I * I = -1 - I)

lemma leadE_I_pow_three (hI : I * I = -1 - I) : I ^ 3 = 1 := by
  linear_combination (I - 1) * hI

lemma leadE_I_pow_one (hI : I * I = -1 - I) (hq : q % 3 = 1) : I ^ q = I := by
  have e : q = 3 * (q / 3) + 1 := by omega
  calc I ^ q = I ^ (3 * (q / 3) + 1) := by rw [← e]
    _ = I := by rw [pow_succ, pow_mul, leadE_I_pow_three I hI, one_pow, one_mul]

lemma leadE_I_pow_two (hI : I * I = -1 - I) (hq : q % 3 = 2) : I ^ q = -1 - I := by
  have e : q = 3 * (q / 3) + 2 := by omega
  calc I ^ q = I ^ (3 * (q / 3) + 2) := by rw [← e]
    _ = -1 - I := by
      rw [pow_add, pow_mul, leadE_I_pow_three I hI, one_pow, one_mul]
      linear_combination hI

lemma leadE_Lam_mul (α β : leadE_Eis) :
    leadE_Lam q I hI (α * β) = leadE_Lam q I hI α * leadE_Lam q I hI β := by
  unfold leadE_Lam
  split_ifs
  · rw [star_mul', map_mul, map_mul]
    ring
  · rw [map_mul]
    ring

lemma leadE_Lam_one : leadE_Lam q I hI 1 = 1 := by
  unfold leadE_Lam
  split_ifs
  · rw [star_one, map_one, one_pow, one_mul, one_pow]
  · rw [map_one, one_pow]

lemma leadE_Lam_congr {α β : leadE_Eis} (h1 : leadE_hom I hI α = leadE_hom I hI β)
    (h2 : leadE_hom I hI (star α) = leadE_hom I hI (star β)) :
    leadE_Lam q I hI α = leadE_Lam q I hI β := by
  unfold leadE_Lam
  rw [h1, h2]

lemma leadE_Lam_periodic [CharP K q] (u v k : ℤ) :
    leadE_Lam q I hI ⟨u + q * k, v⟩ = leadE_Lam q I hI ⟨u, v⟩ ∧
      leadE_Lam q I hI ⟨u, v + q * k⟩ = leadE_Lam q I hI ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply leadE_Lam_congr
    · rw [leadE_hom_apply, leadE_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadE_hom_star, leadE_hom_star]
      push_cast
      rw [hq0]
      ring
  · apply leadE_Lam_congr
    · rw [leadE_hom_apply, leadE_hom_apply]
      push_cast
      rw [hq0]
      ring
    · rw [leadE_hom_star, leadE_hom_star]
      push_cast
      rw [hq0]
      ring

end basic

lemma leadE_neg_one_pow_one {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]
    (hq : q % 3 = 1) : (-1 : K) ^ ((q - 1) / 3) = 1 := by
  have hodd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  have e : (q - 1) / 3 = 2 * ((q - 1) / 6) := by omega
  rw [e, pow_mul, neg_one_sq, one_pow]

section qside

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (I : K)
  (hI : I * I = -1 - I)

lemma leadE_hom_pow (z : leadE_Eis) :
    leadE_hom I hI z ^ q = (z.re : K) + (z.im : K) * I ^ q := by
  rw [leadE_hom_apply, add_pow_char, mul_pow, leadE_intCast_pow, leadE_intCast_pow]

lemma leadE_hom_pow_one (hq : q % 3 = 1) (z : leadE_Eis) :
    leadE_hom I hI z ^ q = leadE_hom I hI z := by
  rw [leadE_hom_pow, leadE_I_pow_one I hI hq, leadE_hom_apply]

lemma leadE_hom_pow_two (hq : q % 3 = 2) (z : leadE_Eis) :
    leadE_hom I hI z ^ q = leadE_hom I hI (star z) := by
  rw [leadE_hom_pow, leadE_I_pow_two I hI hq, leadE_hom_star]

lemma leadE_hom_pow_sub_one (hq : q % 3 = 1) {z : leadE_Eis} (hz : leadE_hom I hI z ≠ 0) :
    leadE_hom I hI z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact leadE_hom_pow_one I hI hq z

lemma leadE_hom_pow_sq_sub_one (hq : q % 3 = 2) {z : leadE_Eis} (hz : leadE_hom I hI z ≠ 0) :
    leadE_hom I hI z ^ ((q - 1) * ((q + 1) / 3) * 3) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, leadE_exp_two hq, pow_mul, leadE_hom_pow_two I hI hq,
    leadE_hom_pow_two I hI hq, star_star]

lemma leadE_Lam_intCast (hq3 : q ≠ 3) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadE_Lam q I hI (n : leadE_Eis) = 1 := by
  have hs : star (n : leadE_Eis) = (n : leadE_Eis) := star_intCast n
  unfold leadE_Lam
  rw [hs, leadE_hom_intCast]
  rcases leadE_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq, ← pow_succ', ← pow_mul]
    have e : (2 + 1) * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact leadE_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, leadE_intCast_pow_sub_one hn, one_pow]

lemma leadE_Lam_root (hq3 : q ≠ 3) (α : leadE_Eis) :
    leadE_Lam q I hI α = 0 ∨ leadE_Lam q I hI α ^ 3 = 1 := by
  have hq2 := (Fact.out : q.Prime).two_le
  unfold leadE_Lam
  rcases leadE_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by
      have : q ≠ 1 := by omega
      omega
    by_cases hT : leadE_hom I hI α = 0
    · left
      rw [hT, zero_mul, zero_pow hm]
    by_cases hT' : leadE_hom I hI (star α) = 0
    · left
      rw [hT', zero_pow (by norm_num), mul_zero, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 3 * 3 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 2 (q - 1), pow_mul, leadE_hom_pow_sub_one I hI hq hT,
      leadE_hom_pow_sub_one I hI hq hT', one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 3 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    by_cases hT : leadE_hom I hI α = 0
    · left
      rw [hT, zero_pow hm]
    right
    rw [← pow_mul]
    exact leadE_hom_pow_sq_sub_one I hI hq hT

lemma leadE_Lam_star_mul (hq3 : q ≠ 3) {α : leadE_Eis} (hα : ¬ (q : ℤ) ∣ leadE_nm α) :
    leadE_Lam q I hI (star α) * leadE_Lam q I hI α = 1 := by
  have hN := leadE_hom_mul_star I hI α
  unfold leadE_Lam
  rw [star_star]
  rcases leadE_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : leadE_hom I hI (star α) * leadE_hom I hI α ^ 2 *
        (leadE_hom I hI α * leadE_hom I hI (star α) ^ 2) =
        (leadE_hom I hI α * leadE_hom I hI (star α)) ^ 3 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact leadE_intCast_pow_sub_one hα
  · have hq' : ¬ q % 3 = 1 := by omega
    simp only [if_neg hq']
    rw [← mul_pow, mul_comm, hN, pow_mul, leadE_intCast_pow_sub_one hα, one_pow]

lemma leadE_Lam_eq_zero (hq3 : q ≠ 3) {α : leadE_Eis} (hα : (q : ℤ) ∣ leadE_nm α) :
    leadE_Lam q I hI α = 0 := by
  have hq2 := (Fact.out : q.Prime).two_le
  have hN := leadE_hom_mul_star I hI α
  rw [(CharP.intCast_eq_zero_iff K q (leadE_nm α)).mpr hα] at hN
  unfold leadE_Lam
  rcases leadE_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by
      have : q ≠ 1 := by omega
      omega
    have e : leadE_hom I hI α * leadE_hom I hI (star α) ^ 2 =
        leadE_hom I hI (star α) * (leadE_hom I hI α * leadE_hom I hI (star α)) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 := by
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ (q + 1) / 3 := by omega
      exact (Nat.mul_pos h1 h2).ne'
    have hT : leadE_hom I hI α = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · exact h
      · have h4 : leadE_hom I hI α ^ q = 0 := by
          rw [leadE_hom_pow_two I hI hq, h]
        exact pow_eq_zero_iff (by omega) |>.mp h4
    rw [hT, zero_pow hm]

lemma leadE_neg_one_pow_two (hq : q % 3 = 2) : (-1 : K) ^ ((q + 1) / 3) = 1 := by
  rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
  · have h2 : (2 : K) = 0 := by
      have h' : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
      rw [h] at h'
      exact_mod_cast h'
    have h1 : (-1 : K) = 1 := by linear_combination -h2
    rw [h1, one_pow]
  · have e : (q + 1) / 3 = 2 * ((q + 1) / 6) := by omega
    rw [e, pow_mul, neg_one_sq, one_pow]

lemma leadE_eq_Lam_one (hq : q % 3 = 1) {π : leadE_Eis} (hπ : ¬ (q : ℤ) ∣ leadE_nm π) {t : K}
    (h : t * (-(leadE_hom I hI π ^ 2 * leadE_hom I hI (star π))) ^ ((q - 1) / 3) = 1) :
    t = leadE_Lam q I hI π := by
  have hN := leadE_hom_mul_star I hI π
  unfold leadE_Lam
  rw [if_pos hq]
  have e1 : (-(leadE_hom I hI π ^ 2 * leadE_hom I hI (star π))) ^ ((q - 1) / 3) =
      (leadE_hom I hI π ^ 2 * leadE_hom I hI (star π)) ^ ((q - 1) / 3) := by
    rw [neg_pow, leadE_neg_one_pow_one hq, one_mul]
  rw [e1] at h
  have e2 : (leadE_hom I hI π ^ 2 * leadE_hom I hI (star π)) ^ ((q - 1) / 3) *
      (leadE_hom I hI π * leadE_hom I hI (star π) ^ 2) ^ ((q - 1) / 3) = 1 := by
    rw [← mul_pow]
    have e3 : leadE_hom I hI π ^ 2 * leadE_hom I hI (star π) *
        (leadE_hom I hI π * leadE_hom I hI (star π) ^ 2) =
        (leadE_hom I hI π * leadE_hom I hI (star π)) ^ 3 := by ring
    rw [e3, hN, ← pow_mul]
    have e : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact leadE_intCast_pow_sub_one hπ
  linear_combination (leadE_hom I hI π * leadE_hom I hI (star π) ^ 2) ^ ((q - 1) / 3) * h -
    t * e2

lemma leadE_eq_Lam_two (hq : q % 3 = 2) {π : leadE_Eis}
    (hπ : leadE_hom I hI π * leadE_hom I hI (star π) ≠ 0) {t : K}
    (h : (-(leadE_hom I hI π ^ 2 * leadE_hom I hI (star π))) ^ ((q + 1) / 3) =
      t * (leadE_hom I hI π * leadE_hom I hI (star π))) :
    t = leadE_Lam q I hI π := by
  have hT : leadE_hom I hI (star π) = leadE_hom I hI π ^ q := (leadE_hom_pow_two I hI hq π).symm
  have hT0 : leadE_hom I hI π ≠ 0 := left_ne_zero_of_mul hπ
  rw [neg_pow, leadE_neg_one_pow_two hq, one_mul, hT] at h
  have e1 : leadE_hom I hI π ^ 2 * leadE_hom I hI π ^ q = leadE_hom I hI π ^ (q + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : leadE_hom I hI π * leadE_hom I hI π ^ q = leadE_hom I hI π ^ (q + 1) := by
    rw [← pow_succ']
  rw [e1, e2, ← pow_mul] at h
  have hm : 3 * ((q + 1) / 3) = q + 1 := by omega
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  have hexp : (q + 2) * ((q + 1) / 3) = (q - 1) * ((q + 1) / 3) + (q + 1) := by
    have e3 : q + 2 = (q - 1) + 3 := by omega
    rw [e3, add_mul, hm]
  unfold leadE_Lam
  rw [if_neg (by omega)]
  apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT0)
  rw [← pow_add, ← hexp]
  exact h.symm

end qside

lemma leadE_exists_I (q : ℕ) [Fact q.Prime] :
    ∃ I : AlgebraicClosure (ZMod q), I * I = -1 - I := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 :
      Polynomial (AlgebraicClosure (ZMod q))).degree ≠ 0 := by
    have h : (Polynomial.X ^ 2 + Polynomial.X + 1 :
        Polynomial (AlgebraicClosure (ZMod q))).degree = 2 := by
      compute_degree!
    rw [h]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨z, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hz
  linear_combination hz

noncomputable def leadE_I (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (leadE_exists_I q)

lemma leadE_I_spec (q : ℕ) [Fact q.Prime] : leadE_I q * leadE_I q = -1 - leadE_I q :=
  Classical.choose_spec (leadE_exists_I q)

lemma leadE_three_ne_zero' (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) :
    (3 : AlgebraicClosure (ZMod q)) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 3] at h'
  exact hq3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_three).mp h')

noncomputable def leadE_cq (q : ℕ) [Fact q.Prime] (α : leadE_Eis) : leadE_Eis :=
  leadE_lift (leadE_I q) (leadE_Lam q (leadE_I q) (leadE_I_spec q) α)

theorem leadE_cq_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0)
    (huv : u ^ 2 - u * v + v ^ 2 = p) (f : ZMod p) (hf : f * f = -1 - f)
    (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) :
    leadE_cq q ⟨u, v⟩ = leadE_chi p hp f hf ((q : ℕ) : ZMod p) := by
  have hI := leadE_I_spec q
  have h3 := leadE_three_ne_zero' q hq3
  obtain ⟨ψ, hψ⟩ := leadE_exists_primitiveChar p q hpq
  have hrec := leadE_recip_K p q hp hpq hu hv huv f hf hfu (leadE_I q) hI h3 ψ hψ
  have hnm : leadE_nm (⟨u, v⟩ : leadE_Eis) = p := by
    rw [leadE_nm_mk]
    exact huv
  have hqN : ¬ (q : ℤ) ∣ leadE_nm (⟨u, v⟩ : leadE_Eis) := by
    rw [hnm]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp h)).symm
  have hcases : ∀ x : ZMod p, leadE_chi p hp f hf x = 0 ∨ leadE_chi p hp f hf x = 1 ∨
      leadE_chi p hp f hf x = ⟨0, 1⟩ ∨ leadE_chi p hp f hf x = ⟨-1, -1⟩ :=
    leadE_chi_cases p hp f hf
  unfold leadE_cq
  rcases leadE_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [← leadE_eq_Lam_one (leadE_I q) hI hq hqN (hrec.1 hq)]
    exact leadE_lift_hom hI h3 (hcases _)
  · have hπ : leadE_hom (leadE_I q) hI ⟨u, v⟩ * leadE_hom (leadE_I q) hI (star ⟨u, v⟩) ≠ 0 := by
      rw [leadE_hom_mul_star, hnm, Int.cast_natCast]
      exact leadE_natCast_ne_zero hpq
    rw [← leadE_eq_Lam_two (leadE_I q) hI hq hπ (hrec.2 hq)]
    exact leadE_lift_hom hI h3 (hcases _)

lemma leadE_cq_star (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) (α : leadE_Eis) :
    leadE_cq q (star α) = star (leadE_cq q α) := by
  have hI := leadE_I_spec q
  have h3 := leadE_three_ne_zero' q hq3
  unfold leadE_cq
  by_cases hα : (q : ℤ) ∣ leadE_nm α
  · rw [leadE_Lam_eq_zero _ hI hq3 hα,
      leadE_Lam_eq_zero _ hI hq3 (α := star α) (by rwa [leadE_nm_star]),
      leadE_lift_zero hI, star_zero]
  · have h1 := leadE_Lam_star_mul _ hI hq3 hα
    have ha : leadE_Lam q (leadE_I q) hI α ^ 3 = 1 :=
      (leadE_Lam_root _ hI hq3 α).resolve_left (fun h0 ↦ by
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1)
    have hb : leadE_Lam q (leadE_I q) hI (star α) ^ 3 = 1 :=
      (leadE_Lam_root _ hI hq3 (star α)).resolve_left (fun h0 ↦ by
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1)
    exact leadE_lift_star_of_mul_eq_one hI h3 hb ha h1

lemma leadE_cq_mul (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) (α β : leadE_Eis) :
    leadE_cq q (α * β) = leadE_cq q α * leadE_cq q β := by
  have hI := leadE_I_spec q
  have h3 := leadE_three_ne_zero' q hq3
  unfold leadE_cq
  rw [leadE_Lam_mul]
  exact leadE_lift_mul hI h3 (leadE_isRoot_of hI (leadE_Lam_root _ hI hq3 α))
    (leadE_isRoot_of hI (leadE_Lam_root _ hI hq3 β))

lemma leadE_cq_one (q : ℕ) [Fact q.Prime] : leadE_cq q 1 = 1 := by
  unfold leadE_cq
  rw [leadE_Lam_one, leadE_lift_one]

lemma leadE_cq_intCast (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    leadE_cq q (n : leadE_Eis) = 1 := by
  unfold leadE_cq
  rw [leadE_Lam_intCast _ (leadE_I_spec q) hq3 hn, leadE_lift_one]

lemma leadE_cq_periodic (q : ℕ) [Fact q.Prime] (u v k : ℤ) :
    leadE_cq q ⟨u + q * k, v⟩ = leadE_cq q ⟨u, v⟩ ∧
      leadE_cq q ⟨u, v + q * k⟩ = leadE_cq q ⟨u, v⟩ := by
  unfold leadE_cq
  rw [(leadE_Lam_periodic _ (leadE_I_spec q) u v k).1,
    (leadE_Lam_periodic _ (leadE_I_spec q) u v k).2]
  exact ⟨rfl, rfl⟩

lemma leadE_cq_mul_star (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) {α : leadE_Eis}
    (hα : ¬ (q : ℤ) ∣ leadE_nm α) : leadE_cq q α * star (leadE_cq q α) = 1 := by
  have hI := leadE_I_spec q
  have h3 := leadE_three_ne_zero' q hq3
  have h1 := leadE_Lam_star_mul _ hI hq3 hα
  have ha : leadE_Lam q (leadE_I q) hI α ^ 3 = 1 :=
    (leadE_Lam_root _ hI hq3 α).resolve_left (fun h0 ↦ by
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1)
  exact leadE_lift_mul_star hI h3 ha

lemma leadE_residue (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {u v : ℤ} (f : ZMod p)
    (hf : f * f = -1 - f) (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) (x : ZMod p) :
    ((((leadE_chi p hp f hf x).re * v - (leadE_chi p hp f hf x).im * u : ℤ) : ZMod p)) =
      (v : ZMod p) * x ^ ((p - 1) / 3) := by
  have h := leadE_hom_chi p hp f hf x
  rw [leadE_hom_apply] at h
  push_cast
  linear_combination (v : ZMod p) * h - ((leadE_chi p hp f hf x).im : ZMod p) * hfu

theorem leadE_cubic_prime (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) :
    leadE_Cubic (q : ℤ) (leadE_cq q) := by
  have hq : q.Prime := Fact.out
  have hndvd : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (q : ℤ) → p ≠ q := by
    intro p _ hd hpq
    exact hd (by rw [hpq])
  have hndvd' : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro p hp hpq h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)).symm
  refine ⟨leadE_cq_one q, fun α β _ _ _ _ ↦ leadE_cq_mul q hq3 α β,
    fun α _ _ ↦ leadE_cq_star q hq3 α, ⟨q, hq.pos, fun u v k ↦ leadE_cq_periodic q u v k⟩, ?_, ?_⟩
  · intro p hp _ hd
    have hpq := hndvd p hp hd
    have e : -(p : leadE_Eis) = ((-(p : ℤ) : ℤ) : leadE_Eis) := by
      push_cast
      rfl
    rw [e]
    exact leadE_cq_intCast q hq3 (by
      rw [dvd_neg]
      exact hndvd' p hp hpq)
  · intro p hp h1 u v hu hv huv hd
    have hpq := hndvd p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hqN : ¬ (q : ℤ) ∣ leadE_nm (⟨u, v⟩ : leadE_Eis) := by
      rw [leadE_nm_mk, huv]
      exact hndvd' p hp hpq
    refine ⟨leadE_cq_mul_star q hq3 hqN, ?_⟩
    obtain ⟨f, hf, hfu⟩ := leadE_exists_f p huv
    rw [leadE_cq_eq p q h1 hq3 hpq hu hv huv f hf hfu, Int.cast_natCast]
    exact leadE_residue p h1 f hf hfu _

def leadE_w (k : ℤ) : leadE_Eis :=
  if k % 3 = 0 then 1 else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

lemma leadE_w_congr {j k : ℤ} (h : j % 3 = k % 3) : leadE_w j = leadE_w k := by
  unfold leadE_w
  rw [h]

lemma leadE_w_add (j k : ℤ) : leadE_w (j + k) = leadE_w j * leadE_w k := by
  have e : (j + k) % 3 = (j % 3 + k % 3) % 3 := Int.add_emod j k 3
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold leadE_w
  rw [e]
  rcases hj with h | h | h <;> rcases hk with h' | h' | h' <;> rw [h, h'] <;> decide

lemma leadE_w_neg (k : ℤ) : leadE_w (-k) = star (leadE_w k) := by
  have e : (-k) % 3 = (3 - k % 3) % 3 := by omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold leadE_w
  rw [e]
  rcases hk with h | h | h <;> rw [h] <;> decide

lemma leadE_w_zero : leadE_w 0 = 1 := by decide

lemma leadE_w_one : leadE_w 1 = ⟨0, 1⟩ := by decide

lemma leadE_w_cases (k : ℤ) :
    leadE_w k = 0 ∨ leadE_w k = 1 ∨ leadE_w k = ⟨0, 1⟩ ∨ leadE_w k = ⟨-1, -1⟩ := by
  unfold leadE_w
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma leadE_w_mul_star (k : ℤ) : leadE_w k * star (leadE_w k) = 1 := by
  unfold leadE_w
  split_ifs <;> decide

lemma leadE_omega_pow (k : ℕ) : (⟨0, 1⟩ : leadE_Eis) ^ k = leadE_w k := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, leadE_w_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← leadE_w_one, ← leadE_w_add]
    congr 1

lemma leadE_lift_pow {F : Type*} [Field F] {f : F} (hf : f * f = -1 - f) (h3 : (3 : F) ≠ 0)
    (k : ℕ) : leadE_lift f (f ^ k) = leadE_w k := by
  have e : leadE_hom f hf ⟨0, 1⟩ = f := by
    rw [leadE_hom_apply]
    simp
  have e2 : f ^ k = leadE_hom f hf (leadE_w k) := by
    rw [← leadE_omega_pow, map_pow, e]
  rw [e2]
  exact leadE_lift_hom hf h3 (leadE_w_cases k)

structure leadE_CubicNat (n : ℕ) (c : leadE_Eis → leadE_Eis) : Prop where
  mul : ∀ α β : leadE_Eis, c (α * β) = c α * c β
  periodic : ∀ α β : leadE_Eis, c (α + (n : leadE_Eis) * β) = c α
  intCast : ∀ m : ℤ, IsCoprime m (n : ℤ) → c (m : leadE_Eis) = 1
  omega : c ⟨0, 1⟩ = leadE_w (((n : ℤ) ^ 2 - 1) / 3)
  recip : ∀ (p : ℕ) (hpr : p.Prime) (hp : p % 3 = 1), ¬ (p : ℤ) ∣ (n : ℤ) → ∀ u v : ℤ,
    u % 3 = 1 → v % 3 = 0 → u ^ 2 - u * v + v ^ 2 = p → ∀ (f : ZMod p) (hf : f * f = -1 - f),
    (u : ZMod p) + (v : ZMod p) * f = 0 → c ⟨u, v⟩ = @leadE_chi p ⟨hpr⟩ hp f hf (n : ZMod p)

lemma leadE_cubicNat_one : leadE_CubicNat 1 (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ (one_mul 1).symm, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · decide
  · intro p hpr hp _ u v _ _ _ f hf _
    have : Fact p.Prime := ⟨hpr⟩
    rw [Nat.cast_one, MulChar.map_one]

lemma leadE_cubicNat_mul {m n : ℕ} {c₁ c₂ : leadE_Eis → leadE_Eis} (hm : ¬ 3 ∣ m)
    (hn : ¬ 3 ∣ n) (h₁ : leadE_CubicNat m c₁) (h₂ : leadE_CubicNat n c₂) :
    leadE_CubicNat (m * n) (fun α ↦ c₁ α * c₂ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β
    show c₁ (α * β) * c₂ (α * β) = c₁ α * c₂ α * (c₁ β * c₂ β)
    rw [h₁.mul, h₂.mul]
    ring
  · intro α β
    show c₁ (α + ((m * n : ℕ) : leadE_Eis) * β) * c₂ (α + ((m * n : ℕ) : leadE_Eis) * β) =
      c₁ α * c₂ α
    have e1 : α + ((m * n : ℕ) : leadE_Eis) * β = α + (m : leadE_Eis) * ((n : leadE_Eis) * β) := by
      push_cast
      ring
    have e2 : α + ((m * n : ℕ) : leadE_Eis) * β = α + (n : leadE_Eis) * ((m : leadE_Eis) * β) := by
      push_cast
      ring
    nth_rewrite 1 [e1]
    rw [h₁.periodic, e2, h₂.periodic]
  · intro k hk
    have hk' : IsCoprime k ((m : ℤ) * (n : ℤ)) := by exact_mod_cast hk
    show c₁ (k : leadE_Eis) * c₂ (k : leadE_Eis) = 1
    rw [h₁.intCast k (IsCoprime.of_mul_right_left hk'),
      h₂.intCast k (IsCoprime.of_mul_right_right hk'), one_mul]
  · show c₁ ⟨0, 1⟩ * c₂ ⟨0, 1⟩ = leadE_w ((((m * n : ℕ) : ℤ) ^ 2 - 1) / 3)
    rw [h₁.omega, h₂.omega, ← leadE_w_add]
    obtain ⟨A, hA⟩ : (3 : ℤ) ∣ (m : ℤ) ^ 2 - 1 := by
      have h : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
      obtain ⟨i, r, hi, hr⟩ : ∃ i r : ℤ, (m : ℤ) = 3 * i + r ∧ (r = 1 ∨ r = 2) :=
        ⟨(m : ℤ) / 3, (m : ℤ) % 3, by omega, h⟩
      rw [hi]
      rcases hr with rfl | rfl
      · exact ⟨3 * i ^ 2 + 2 * i, by ring⟩
      · exact ⟨3 * i ^ 2 + 4 * i + 1, by ring⟩
    obtain ⟨B, hB⟩ : (3 : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
      have h : (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2 := by omega
      obtain ⟨i, r, hi, hr⟩ : ∃ i r : ℤ, (n : ℤ) = 3 * i + r ∧ (r = 1 ∨ r = 2) :=
        ⟨(n : ℤ) / 3, (n : ℤ) % 3, by omega, h⟩
      rw [hi]
      rcases hr with rfl | rfl
      · exact ⟨3 * i ^ 2 + 2 * i, by ring⟩
      · exact ⟨3 * i ^ 2 + 4 * i + 1, by ring⟩
    have e3 : (((m * n : ℕ) : ℤ) ^ 2 - 1) = 3 * (3 * A * B + A + B) := by
      push_cast
      linear_combination ((n : ℤ) ^ 2) * hA + (3 * A + 1) * hB
    rw [hA, hB, e3, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
    apply leadE_w_congr
    have e4 : 3 * A * B + A + B = A + B + 3 * (A * B) := by ring
    rw [e4, Int.add_mul_emod_self_left]
  · intro p hpr hp hd u v hu hv huv f hf hfu
    have : Fact p.Prime := ⟨hpr⟩
    have hd' : ¬ (p : ℤ) ∣ (m : ℤ) * (n : ℤ) := by
      intro h
      apply hd
      exact_mod_cast h
    show c₁ ⟨u, v⟩ * c₂ ⟨u, v⟩ = _
    rw [h₁.recip p hpr hp (fun h ↦ hd' (Dvd.dvd.mul_right h _)) u v hu hv huv f hf hfu,
      h₂.recip p hpr hp (fun h ↦ hd' (Dvd.dvd.mul_left h _)) u v hu hv huv f hf hfu,
      Nat.cast_mul, map_mul]

lemma leadE_cubicNat_prime (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) :
    leadE_CubicNat q (leadE_cq q) := by
  have hq : q.Prime := Fact.out
  have hI := leadE_I_spec q
  have h3 := leadE_three_ne_zero' q hq3
  have hq0 : ((q : ℕ) : AlgebraicClosure (ZMod q)) = 0 := CharP.cast_eq_zero _ q
  refine ⟨leadE_cq_mul q hq3, ?_, ?_, ?_, ?_⟩
  · intro α β
    unfold leadE_cq
    congr 1
    apply leadE_Lam_congr
    · rw [map_add, map_mul, map_natCast, hq0, zero_mul, add_zero]
    · rw [star_add, star_mul', star_natCast, map_add, map_mul, map_natCast, hq0, zero_mul,
        add_zero]
  · intro m hm
    apply leadE_cq_intCast q hq3
    intro hd
    have h1 : IsUnit (q : ℤ) := hm.symm.isUnit_of_dvd' dvd_rfl hd
    have h2 := Int.isUnit_iff.mp h1
    have h3' := hq.two_le
    omega
  ·
    have eω : leadE_hom (leadE_I q) hI ⟨0, 1⟩ = leadE_I q := by
      rw [leadE_hom_apply]
      simp
    unfold leadE_cq leadE_Lam
    rcases leadE_mod_three hq hq3 with hq1 | hq2
    · rw [if_pos hq1]
      have es : star (⟨0, 1⟩ : leadE_Eis) = ⟨-1, -1⟩ := by decide
      have eω2 : leadE_hom (leadE_I q) hI ⟨-1, -1⟩ = -1 - leadE_I q := by
        rw [leadE_hom_apply]
        push_cast
        ring
      have e1 : leadE_I q * (-1 - leadE_I q) ^ 2 = leadE_I q ^ 2 := by
        rw [pow_two, leadE_f2_mul_f2 hI, pow_two]
      rw [es, eω, eω2, e1, ← pow_mul, leadE_lift_pow hI h3]
      apply leadE_w_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
      have e2 : (3 * k + 1 - 1) / 3 = k := by omega
      have e3 : (((3 * k + 1 : ℕ) : ℤ) ^ 2 - 1) = 3 * (3 * (k : ℤ) ^ 2 + 2 * k) := by
        push_cast
        ring
      rw [e2, e3, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
      push_cast
      have e4 : 3 * (k : ℤ) ^ 2 + 2 * k = 2 * k + 3 * (k : ℤ) ^ 2 := by ring
      rw [e4, Int.add_mul_emod_self_left]
    · rw [if_neg (by omega), eω, leadE_lift_pow hI h3]
      apply leadE_w_congr
      obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
      have e2 : (3 * k + 2 - 1) * ((3 * k + 2 + 1) / 3) = (3 * k + 1) * (k + 1) := by
        have e5 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        have e6 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
        rw [e5, e6]
      have e3 : (((3 * k + 2 : ℕ) : ℤ) ^ 2 - 1) = 3 * ((3 * (k : ℤ) + 1) * (k + 1)) := by
        push_cast
        ring
      rw [e2, e3, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
      push_cast
      rfl
  · intro p hpr hp hd u v hu hv huv f hf hfu
    have : Fact p.Prime := ⟨hpr⟩
    have hpq : p ≠ q := by
      intro h
      apply hd
      rw [h]
    exact leadE_cq_eq p q hp hq3 hpq hu hv huv f hf hfu

lemma leadE_exists_cubicNat (n : ℕ) (hn : ¬ 3 ∣ n) : ∃ c, leadE_CubicNat n c := by
  induction n using induction_on_primes with
  | zero => exact absurd (dvd_zero 3) hn
  | one => exact ⟨_, leadE_cubicNat_one⟩
  | prime_mul p n hp ih =>
    have hp3 : ¬ 3 ∣ p := fun h ↦ hn (Dvd.dvd.mul_right h n)
    have hn3 : ¬ 3 ∣ n := fun h ↦ hn (Dvd.dvd.mul_left h p)
    obtain ⟨c₂, h₂⟩ := ih hn3
    have : Fact p.Prime := ⟨hp⟩
    have hp3' : p ≠ 3 := by
      rintro rfl
      exact hp3 dvd_rfl
    exact ⟨_, leadE_cubicNat_mul hp3 hn3 (leadE_cubicNat_prime p hp3') h₂⟩

lemma leadE_isCoprime_coords {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : a ^ 2 - a * b + b ^ 2 = p) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr (hqg.trans (Int.gcd_dvd_natAbs_left a b))
  have hqb : (q : ℤ) ∣ b := Int.natCast_dvd.mpr (hqg.trans (Int.gcd_dvd_natAbs_right a b))
  obtain ⟨a', rfl⟩ := hqa
  obtain ⟨b', rfl⟩ := hqb
  have h1 : (q : ℤ) * q ∣ (p : ℤ) := ⟨a' ^ 2 - a' * b' + b' ^ 2, by rw [← hab]; ring⟩
  have h2 : q * q ∣ p := by exact_mod_cast h1
  have h3 : q ∣ p := (Dvd.intro _ rfl).trans h2
  have h4 : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h3
  rw [h4] at h2
  have h5 : p * p ≤ p := Nat.le_of_dvd hp.pos h2
  have h6 := hp.two_le
  nlinarith

lemma leadE_cubicNat_apply {n : ℕ} {c : leadE_Eis → leadE_Eis} (hc : leadE_CubicNat n c)
    (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {u v : ℤ} (hu : u % 3 = 1) (hv : v % 3 = 0)
    (huv : u ^ 2 - u * v + v ^ 2 = p) (f : ZMod p) (hf : f * f = -1 - f)
    (hfu : (u : ZMod p) + (v : ZMod p) * f = 0) {m : ℤ} (hm : m.natAbs = n)
    (hpm : (m : ZMod p) ≠ 0) :
    c ⟨u, v⟩ = leadE_chi p hp f hf (m : ZMod p) := by
  have hd : ¬ (p : ℤ) ∣ (n : ℤ) := by
    rw [← hm, Int.dvd_natAbs]
    intro h
    exact hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr h)
  rw [hc.recip p (Fact.out : p.Prime) hp hd u v hu hv huv f hf hfu]
  rcases Int.natAbs_eq m with h | h
  · rw [hm] at h
    rw [h]
    simp
  · rw [hm] at h
    have e : (m : ZMod p) = (-1) * ((n : ℕ) : ZMod p) := by
      rw [h]
      push_cast
      ring
    rw [e, map_mul, leadE_chi_neg_one, one_mul]

theorem leadE_chi_three (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 1)
    (hb : b % 3 = 0) (hab : a ^ 2 - a * b + b ^ 2 = p) (f : ZMod p) (hf : f * f = -1 - f)
    (hfa : (a : ZMod p) + (b : ZMod p) * f = 0) :
    leadE_chi p hp f hf 3 = leadE_w (b / 3) := by
  have hpr : p.Prime := Fact.out
  have hp7 : 7 ≤ p := leadE_seven_le p hp
  have h3 : (3 : ZMod p) ≠ 0 := leadE_three_ne_zero p hp
  have ha0 : (a : ZMod p) ≠ 0 := leadE_re_ne_zero p hab
  have hb0 : (b : ZMod p) ≠ 0 := leadE_im_ne_zero p hab
  have hf0 : f ≠ 0 := leadE_f_ne_zero hf
  have hf1 : 1 - f ≠ 0 := fun h ↦ leadE_f_ne_one hf h3 (sub_eq_zero.mp h).symm
  have e1 : (a : ZMod p) = (-1) * ((b : ZMod p) * f) := by linear_combination hfa
  have e2 : ((a + b : ℤ) : ZMod p) = (b : ZMod p) * (1 - f) := by
    push_cast
    linear_combination hfa
  have e3 : (3 : ZMod p) = (-1) * ((f * (1 - f)) * (f * (1 - f))) := by
    linear_combination (f * f - 3 * f + 3) * hf
  have hab0 : ((a + b : ℤ) : ZMod p) ≠ 0 := by
    rw [e2]
    exact mul_ne_zero hb0 hf1
  set χ := leadE_chi p hp f hf with hχ
  have hX : χ (a : ZMod p) = χ (b : ZMod p) * χ f := by
    rw [e1, map_mul, map_mul, hχ, leadE_chi_neg_one, one_mul]
  have hS : χ ((a + b : ℤ) : ZMod p) = χ (b : ZMod p) * χ (1 - f) := by
    rw [e2, map_mul]
  have h3' : χ 3 = (χ f * χ (1 - f)) * (χ f * χ (1 - f)) := by
    rw [e3, map_mul, map_mul, map_mul, hχ, leadE_chi_neg_one, one_mul]
  have hY3 : χ (b : ZMod p) ^ 3 = 1 := leadE_chi_pow_three_apply p hp f hf hb0
  have hmain : χ 3 = χ f * χ ((a + b : ℤ) : ZMod p) ^ 2 * χ (a : ZMod p) := by
    rw [hX, hS, h3']
    linear_combination (-(χ f ^ 2 * χ (1 - f) ^ 2)) * hY3
  have hZ : χ f = leadE_w (((p - 1) / 3 : ℕ) : ℤ) := by
    rw [hχ, leadE_chi_apply]
    exact leadE_lift_pow hf h3 _
  have hcop : IsCoprime a b := leadE_isCoprime_coords hpr hab
  have ha3 : ¬ 3 ∣ a.natAbs := by
    intro h
    have h' : (3 : ℤ) ∣ a := Int.natCast_dvd.mpr h
    omega
  obtain ⟨c₁, hc₁⟩ := leadE_exists_cubicNat a.natAbs ha3
  have hXw : χ (a : ZMod p) = leadE_w ((a ^ 2 - 1) / 3) := by
    rw [hχ, ← leadE_cubicNat_apply hc₁ p hp ha hb hab f hf hfa rfl ha0]
    have e : (⟨a, b⟩ : leadE_Eis) = (b : leadE_Eis) * ⟨0, 1⟩ +
        ((a.natAbs : ℕ) : leadE_Eis) * ((a.sign : ℤ) : leadE_Eis) := by
      have e' : ((a.natAbs : ℕ) : leadE_Eis) * ((a.sign : ℤ) : leadE_Eis) = (a : leadE_Eis) := by
        have h : ((a.natAbs : ℕ) : ℤ) * a.sign = a := by
          rw [mul_comm]
          exact Int.sign_mul_natAbs a
        have h2 : ((a.natAbs : ℕ) : leadE_Eis) * ((a.sign : ℤ) : leadE_Eis) =
            ((((a.natAbs : ℕ) : ℤ) * a.sign : ℤ) : leadE_Eis) := by
          rw [Int.cast_mul, Int.cast_natCast]
        rw [h2, h]
      rw [e']
      refine QuadraticAlgebra.ext ?_ ?_
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
    have hcop' : IsCoprime b (a.natAbs : ℤ) := by
      rcases Int.natAbs_eq a with h | h
      · rw [← h]
        exact hcop.symm
      · have h2 : (a.natAbs : ℤ) = -a := by omega
        rw [h2]
        exact hcop.symm.neg_right
    rw [e, hc₁.periodic, hc₁.mul, hc₁.intCast b hcop', one_mul, hc₁.omega]
    rw [Int.natCast_natAbs, sq_abs]
  have hab3 : ¬ 3 ∣ (a + b).natAbs := by
    intro h
    have h' : (3 : ℤ) ∣ a + b := Int.natCast_dvd.mpr h
    omega
  obtain ⟨c₂, hc₂⟩ := leadE_exists_cubicNat (a + b).natAbs hab3
  have hSw : χ ((a + b : ℤ) : ZMod p) ^ 2 = leadE_w (((a + b) ^ 2 - 1) / 3) := by
    rw [hχ, ← leadE_cubicNat_apply hc₂ p hp ha hb hab f hf hfa rfl hab0]
    have e : (⟨a, b⟩ : leadE_Eis) = (a : leadE_Eis) * ⟨1, -1⟩ +
        (((a + b).natAbs : ℕ) : leadE_Eis) * (((a + b).sign : ℤ) : leadE_Eis) * ⟨0, 1⟩ := by
      have e' : (((a + b).natAbs : ℕ) : leadE_Eis) * (((a + b).sign : ℤ) : leadE_Eis) =
          ((a + b : ℤ) : leadE_Eis) := by
        have h : (((a + b).natAbs : ℕ) : ℤ) * (a + b).sign = a + b := by
          rw [mul_comm]
          exact Int.sign_mul_natAbs (a + b)
        have h2 : (((a + b).natAbs : ℕ) : leadE_Eis) * (((a + b).sign : ℤ) : leadE_Eis) =
            (((((a + b).natAbs : ℕ) : ℤ) * (a + b).sign : ℤ) : leadE_Eis) := by
          rw [Int.cast_mul, Int.cast_natCast]
        rw [h2, h]
      rw [e']
      refine QuadraticAlgebra.ext ?_ ?_
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
    have hcop1 : IsCoprime a (a + b) := by
      obtain ⟨x, y, hxy⟩ := hcop
      exact ⟨x - y, y, by linear_combination hxy⟩
    have hcop' : IsCoprime a (((a + b).natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq (a + b) with h | h
      · rw [← h]
        exact hcop1
      · have h2 : (((a + b).natAbs : ℕ) : ℤ) = -(a + b) := by omega
        rw [h2]
        exact hcop1.neg_right
    have hcop3 : IsCoprime (-3 : ℤ) (((a + b).natAbs : ℕ) : ℤ) := by
      have h1 : Nat.Coprime 3 (a + b).natAbs :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hab3
      have h2 : IsCoprime ((3 : ℕ) : ℤ) (((a + b).natAbs : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr h1
      exact_mod_cast h2.neg_left
    have elam : (⟨1, -1⟩ : leadE_Eis) * ⟨1, -1⟩ = ((-3 : ℤ) : leadE_Eis) * ⟨0, 1⟩ := by decide
    rw [e, mul_assoc, hc₂.periodic, hc₂.mul, hc₂.intCast a hcop', one_mul, pow_two, ← hc₂.mul,
      elam, hc₂.mul, hc₂.intCast (-3) hcop3, one_mul, hc₂.omega]
    rw [Int.natCast_natAbs, sq_abs]
  rw [hmain, hZ, hSw, hXw, ← leadE_w_add, ← leadE_w_add]
  apply leadE_w_congr
  obtain ⟨m, rfl⟩ : ∃ m, a = 3 * m + 1 := ⟨a / 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, b = 3 * n := ⟨b / 3, by omega⟩
  have hpz : ((p - 1 : ℕ) : ℤ) = 3 * (3 * m ^ 2 + 2 * m - 3 * m * n - n + 3 * n ^ 2) := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      have : 1 ≤ p := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [h1, ← hab]
    ring
  have hE1 : (((p - 1) / 3 : ℕ) : ℤ) = 3 * m ^ 2 + 2 * m - 3 * m * n - n + 3 * n ^ 2 := by
    have h1 : (((p - 1) / 3 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) / 3 := Int.natCast_div _ _
    rw [h1, hpz, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
  have hE2 : ((3 * m + 1 + 3 * n) ^ 2 - 1) / 3 = 3 * (m + n) ^ 2 + 2 * (m + n) := by
    have h1 : (3 * m + 1 + 3 * n) ^ 2 - 1 = 3 * (3 * (m + n) ^ 2 + 2 * (m + n)) := by ring
    rw [h1, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
  have hE3 : ((3 * m + 1) ^ 2 - 1) / 3 = 3 * m ^ 2 + 2 * m := by
    have h1 : (3 * m + 1) ^ 2 - 1 = 3 * (3 * m ^ 2 + 2 * m) := by ring
    rw [h1, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]
  have hE4 : 3 * n / 3 = n := Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)
  rw [hE1, hE2, hE3, hE4]
  have e : 3 * m ^ 2 + 2 * m - 3 * m * n - n + 3 * n ^ 2 + (3 * (m + n) ^ 2 + 2 * (m + n)) +
      (3 * m ^ 2 + 2 * m) = n + 3 * (3 * m ^ 2 + 2 * m + m * n + 2 * n ^ 2) := by ring
  rw [e, Int.add_mul_emod_self_left]

def leadE_c3 (α : leadE_Eis) : leadE_Eis := leadE_w (α.im / 3)

theorem leadE_cubic_three : leadE_Cubic 3 leadE_c3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro α β ha hb hc hd
    unfold leadE_c3
    rw [← leadE_w_add]
    apply leadE_w_congr
    rw [QuadraticAlgebra.im_mul]
    obtain ⟨a', ha'⟩ : ∃ k, α.re = 3 * k + 1 := ⟨α.re / 3, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ k, α.im = 3 * k := ⟨α.im / 3, by omega⟩
    obtain ⟨c', hc'⟩ : ∃ k, β.re = 3 * k + 1 := ⟨β.re / 3, by omega⟩
    obtain ⟨d', hd'⟩ : ∃ k, β.im = 3 * k := ⟨β.im / 3, by omega⟩
    rw [ha', hb', hc', hd']
    have e : (3 * a' + 1) * (3 * d') + 3 * b' * (3 * c' + 1) + -1 * (3 * b') * (3 * d') =
        3 * (b' + d' + 3 * (a' * d' + b' * c' - b' * d')) := by ring
    rw [e, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0), Int.add_mul_emod_self_left]
  · intro α _ hb
    unfold leadE_c3
    rw [QuadraticAlgebra.im_star, ← leadE_w_neg]
    congr 1
    omega
  · refine ⟨9, by norm_num, fun u v k ↦ ⟨rfl, ?_⟩⟩
    unfold leadE_c3
    apply leadE_w_congr
    show (v + ((9 : ℕ) : ℤ) * k) / 3 % 3 = v / 3 % 3
    push_cast
    omega
  · intro p _ _ _
    unfold leadE_c3
    rw [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_natCast]
    decide
  · intro p hp h1 u v hu hv huv _
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨leadE_w_mul_star _, ?_⟩
    obtain ⟨f, hf, hfu⟩ := leadE_exists_f p huv
    have h := leadE_chi_three p h1 hu hv huv f hf hfu
    have h2 := leadE_residue p h1 f hf hfu (3 : ZMod p)
    rw [h] at h2
    have e : ((3 : ℤ) : ZMod p) = 3 := by norm_num
    rw [e]
    exact h2

structure leadE_Quad (d : ℤ) (κ : leadE_Eis → ℤ) : Prop where
  one : κ 1 = 1
  mul : ∀ α β : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → β.re % 3 = 1 → β.im % 3 = 0 →
    κ (α * β) = κ α * κ β
  conj : ∀ α : leadE_Eis, α.re % 3 = 1 → α.im % 3 = 0 → κ (star α) = κ α
  periodic : ∃ M : ℕ, 0 < M ∧ ∀ u v k : ℤ,
    κ ⟨u + M * k, v⟩ = κ ⟨u, v⟩ ∧ κ ⟨u, v + M * k⟩ = κ ⟨u, v⟩
  inert : ∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 2 →
    ((p : ℤ) ∣ d → κ (-(p : leadE_Eis)) = 0) ∧ (¬ (p : ℤ) ∣ d → κ (-(p : leadE_Eis)) = 1)
  split : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ u v : ℤ, u % 3 = 1 → v % 3 = 0 →
    u ^ 2 - u * v + v ^ 2 = p →
    ((p : ℤ) ∣ d → κ ⟨u, v⟩ = 0) ∧
    (¬ (p : ℤ) ∣ d → κ ⟨u, v⟩ ^ 2 = 1 ∧ ((κ ⟨u, v⟩ : ℤ) : ZMod p) = (d : ZMod p) ^ (p / 2))

theorem leadE_good_of_quad_cubic {d : ℤ} {κ : leadE_Eis → ℤ} {c : leadE_Eis → leadE_Eis}
    (hκ : leadE_Quad d κ) (hc : leadE_Cubic d c) :
    leadE_Good d (fun α ↦ ((κ α : ℤ) : leadE_Eis) * c α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((κ 1 : ℤ) : leadE_Eis) * c 1 = 1
    rw [hκ.one, hc.one, Int.cast_one, one_mul]
  · intro α β ha hb hc' hd
    show ((κ (α * β) : ℤ) : leadE_Eis) * c (α * β) =
      ((κ α : ℤ) : leadE_Eis) * c α * (((κ β : ℤ) : leadE_Eis) * c β)
    rw [hκ.mul α β ha hb hc' hd, hc.mul α β ha hb hc' hd]
    push_cast
    ring
  · intro α ha hb
    show ((κ (star α) : ℤ) : leadE_Eis) * c (star α) = star (((κ α : ℤ) : leadE_Eis) * c α)
    rw [hκ.conj α ha hb, hc.conj α ha hb, star_mul', star_intCast]
  · obtain ⟨M₁, hM₁, hp₁⟩ := hκ.periodic
    obtain ⟨M₂, hM₂, hp₂⟩ := hc.periodic
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun u v k ↦ ?_⟩
    have e1 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₁ : ℤ) * (M₂ * k) := by
      push_cast
      ring
    have e2 : ((M₁ * M₂ : ℕ) : ℤ) * k = (M₂ : ℤ) * (M₁ * k) := by
      push_cast
      ring
    constructor
    · show ((κ ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ : ℤ) : leadE_Eis) *
        c ⟨u + ((M₁ * M₂ : ℕ) : ℤ) * k, v⟩ = ((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩
      rw [e1, (hp₁ u v _).1, ← e1, e2, (hp₂ u v _).1]
    · show ((κ ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ : ℤ) : leadE_Eis) *
        c ⟨u, v + ((M₁ * M₂ : ℕ) : ℤ) * k⟩ = ((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩
      rw [e1, (hp₁ u v _).2, ← e1, e2, (hp₂ u v _).2]
  · intro p hp h2 hp2
    constructor
    · intro hd
      show ((κ (-(p : leadE_Eis)) : ℤ) : leadE_Eis) * c (-(p : leadE_Eis)) = 0
      rw [(hκ.inert p hp h2 hp2).1 hd, Int.cast_zero, zero_mul]
    · intro hd
      show ((κ (-(p : leadE_Eis)) : ℤ) : leadE_Eis) * c (-(p : leadE_Eis)) = 1
      rw [(hκ.inert p hp h2 hp2).2 hd, hc.inert p hp h2 hd, Int.cast_one, one_mul]
  · intro p hp h1 u v hu hv huv
    constructor
    · intro hd
      show ((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩ = 0
      rw [(hκ.split p hp h1 u v hu hv huv).1 hd, Int.cast_zero, zero_mul]
    · intro hd
      obtain ⟨hκ2, hκp⟩ := (hκ.split p hp h1 u v hu hv huv).2 hd
      obtain ⟨hcu, hcp⟩ := hc.split p hp h1 u v hu hv huv hd
      have : Fact p.Prime := ⟨hp⟩
      have hp7 : 7 ≤ p := leadE_seven_le p h1
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · exact h
      constructor
      · show ((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩ *
          star (((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩) = 1
        rw [star_mul', star_intCast]
        have e : ((κ ⟨u, v⟩ : ℤ) : leadE_Eis) ^ 2 = 1 := by
          rw [← Int.cast_pow, hκ2, Int.cast_one]
        linear_combination (c ⟨u, v⟩ * star (c ⟨u, v⟩)) * e + hcu
      · show (((((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩).re * v -
          (((κ ⟨u, v⟩ : ℤ) : leadE_Eis) * c ⟨u, v⟩).im * u : ℤ) : ZMod p) *
            (d : ZMod p) ^ ((p - 1) / 6) = (v : ZMod p)
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        have hd0 : (d : ZMod p) ≠ 0 := by
          intro h
          exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
        have hpow : (d : ZMod p) ^ (p / 2) * (d : ZMod p) ^ ((p - 1) / 3) *
            (d : ZMod p) ^ ((p - 1) / 6) = 1 := by
          rw [← pow_add, ← pow_add]
          have e : p / 2 + (p - 1) / 3 + (p - 1) / 6 = p - 1 := by omega
          rw [e]
          exact ZMod.pow_card_sub_one_eq_one hd0
        push_cast at hcp ⊢
        rw [hκp]
        linear_combination ((d : ZMod p) ^ (p / 2) * (d : ZMod p) ^ ((p - 1) / 6)) * hcp +
          (v : ZMod p) * hpow

lemma leadE_nm_add_left (u v t : ℤ) :
    leadE_nm (⟨u + t, v⟩ : leadE_Eis) = leadE_nm (⟨u, v⟩ : leadE_Eis) + t * (2 * u + t - v) := by
  rw [leadE_nm_mk, leadE_nm_mk]
  ring

lemma leadE_nm_add_right (u v t : ℤ) :
    leadE_nm (⟨u, v + t⟩ : leadE_Eis) = leadE_nm (⟨u, v⟩ : leadE_Eis) + t * (2 * v + t - u) := by
  rw [leadE_nm_mk, leadE_nm_mk]
  ring

lemma leadE_nm_pos_of_mem {α : leadE_Eis} (h1 : α.re % 3 = 1) : 0 < leadE_nm α := by
  apply leadE_nm_pos
  rintro rfl
  rw [QuadraticAlgebra.re_zero] at h1
  omega

noncomputable def leadE_kappaA (d : ℤ) (α : leadE_Eis) : ℤ :=
  if leadE_nm α % 2 = 1 then jacobiSym d (leadE_nm α).toNat else 0

lemma leadE_jacobi_congr (d : ℤ) {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hodd : n % 2 = 1)
    (t : ℤ) (h : m = n + (4 * d.natAbs : ℕ) * t) :
    m % 2 = 1 ∧ jacobiSym d m.toNat = jacobiSym d n.toNat := by
  have hm2 : m % 2 = 1 := by
    rw [h]
    push_cast
    have e : n + 4 * |d| * t = n + 2 * (2 * |d| * t) := by ring
    rw [e, Int.add_mul_emod_self_left]
    exact hodd
  refine ⟨hm2, ?_⟩
  have hmo : Odd m.toNat := by
    rw [Nat.odd_iff]
    omega
  have hno : Odd n.toNat := by
    rw [Nat.odd_iff]
    omega
  rw [jacobiSym.mod_right d hmo, jacobiSym.mod_right d hno]
  congr 1
  have e1 : ((m.toNat % (4 * d.natAbs) : ℕ) : ℤ) = m % ((4 * d.natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.toNat_of_nonneg hm]
  have e2 : ((n.toNat % (4 * d.natAbs) : ℕ) : ℤ) = n % ((4 * d.natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.toNat_of_nonneg hn]
  have e3 : m % ((4 * d.natAbs : ℕ) : ℤ) = n % ((4 * d.natAbs : ℕ) : ℤ) := by
    rw [h, Int.add_mul_emod_self_left]
  exact_mod_cast e1.trans (e3.trans e2.symm)

lemma leadE_jacobi_prime (p : ℕ) [Fact p.Prime] (d : ℤ) :
    ((jacobiSym d p : ℤ) : ZMod p) = (d : ZMod p) ^ (p / 2) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]

lemma leadE_gcd_eq_one {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    d.gcd (p : ℤ) = 1 := by
  rw [Int.gcd_comm]
  exact Int.isCoprime_iff_gcd_eq_one.mp
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hd)

lemma leadE_gcd_ne_one {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : (p : ℤ) ∣ d) :
    d.gcd (p : ℤ) ≠ 1 := by
  intro h
  have h1 : (p : ℤ) ∣ ((d.gcd (p : ℤ) : ℕ) : ℤ) := Int.dvd_coe_gcd hd dvd_rfl
  rw [h] at h1
  exact leadE_not_dvd_one hp (by exact_mod_cast h1)

theorem leadE_quad_kappaA (d : ℤ) (hd : d ≠ 0) : leadE_Quad d (leadE_kappaA d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leadE_kappaA
    rw [leadE_nm_one]
    simp
  · intro α β ha _ hc _
    have hα := leadE_nm_pos_of_mem ha
    have hβ := leadE_nm_pos_of_mem hc
    unfold leadE_kappaA
    rw [leadE_nm_mul]
    by_cases h1 : leadE_nm α % 2 = 1
    · by_cases h2 : leadE_nm β % 2 = 1
      · have h3 : (leadE_nm α * leadE_nm β) % 2 = 1 := by
          rw [Int.mul_emod, h1, h2]
          rfl
        rw [if_pos h1, if_pos h2, if_pos h3, Int.toNat_mul hα.le hβ.le,
          jacobiSym.mul_right' d (by omega) (by omega)]
      · have h3 : ¬ (leadE_nm α * leadE_nm β) % 2 = 1 := by
          rw [Int.mul_emod]
          have : leadE_nm β % 2 = 0 := by omega
          rw [this]
          simp
        rw [if_neg h2, if_neg h3, mul_zero]
    · have h3 : ¬ (leadE_nm α * leadE_nm β) % 2 = 1 := by
        rw [Int.mul_emod]
        have : leadE_nm α % 2 = 0 := by omega
        rw [this]
        simp
      rw [if_neg h1, if_neg h3, zero_mul]
  · intro α _ _
    unfold leadE_kappaA
    rw [leadE_nm_star]
  · refine ⟨4 * d.natAbs, by have := Int.natAbs_pos.mpr hd; omega, fun u v k ↦ ?_⟩
    have hn0 : ∀ z : leadE_Eis, 0 ≤ leadE_nm z := leadE_nm_nonneg
    constructor
    · unfold leadE_kappaA
      by_cases h1 : leadE_nm (⟨u, v⟩ : leadE_Eis) % 2 = 1
      · obtain ⟨h2, h3⟩ := leadE_jacobi_congr d (hn0 ⟨u + ((4 * d.natAbs : ℕ) : ℤ) * k, v⟩)
          (hn0 ⟨u, v⟩) h1 (k * (2 * u + ((4 * d.natAbs : ℕ) : ℤ) * k - v)) (by
            rw [leadE_nm_add_left]
            ring)
        rw [if_pos h1, if_pos h2, h3]
      · have h2 : ¬ leadE_nm (⟨u + ((4 * d.natAbs : ℕ) : ℤ) * k, v⟩ : leadE_Eis) % 2 = 1 := by
          rw [leadE_nm_add_left]
          push_cast
          have e : leadE_nm (⟨u, v⟩ : leadE_Eis) + 4 * |d| * k * (2 * u + 4 * |d| * k - v) =
              leadE_nm (⟨u, v⟩ : leadE_Eis) + 2 * (2 * |d| * k * (2 * u + 4 * |d| * k - v)) := by
            ring
          rw [e, Int.add_mul_emod_self_left]
          exact h1
        rw [if_neg h1, if_neg h2]
    · unfold leadE_kappaA
      by_cases h1 : leadE_nm (⟨u, v⟩ : leadE_Eis) % 2 = 1
      · obtain ⟨h2, h3⟩ := leadE_jacobi_congr d (hn0 ⟨u, v + ((4 * d.natAbs : ℕ) : ℤ) * k⟩)
          (hn0 ⟨u, v⟩) h1 (k * (2 * v + ((4 * d.natAbs : ℕ) : ℤ) * k - u)) (by
            rw [leadE_nm_add_right]
            ring)
        rw [if_pos h1, if_pos h2, h3]
      · have h2 : ¬ leadE_nm (⟨u, v + ((4 * d.natAbs : ℕ) : ℤ) * k⟩ : leadE_Eis) % 2 = 1 := by
          rw [leadE_nm_add_right]
          push_cast
          have e : leadE_nm (⟨u, v⟩ : leadE_Eis) + 4 * |d| * k * (2 * v + 4 * |d| * k - u) =
              leadE_nm (⟨u, v⟩ : leadE_Eis) + 2 * (2 * |d| * k * (2 * v + 4 * |d| * k - u)) := by
            ring
          rw [e, Int.add_mul_emod_self_left]
          exact h1
        rw [if_neg h1, if_neg h2]
  · intro p hp _ hp2
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hnm : leadE_nm (-(p : leadE_Eis)) = ((p ^ 2 : ℕ) : ℤ) := by
      rw [leadE_nm_neg, leadE_nm_natCast]
      push_cast
      rfl
    have hpar : ((p ^ 2 : ℕ) : ℤ) % 2 = 1 := by
      have h : (p ^ 2) % 2 = 1 := by
        rw [Nat.pow_mod, hodd]
      omega
    unfold leadE_kappaA
    rw [hnm, if_pos hpar, Int.toNat_natCast, jacobiSym.pow_right]
    constructor
    · intro hd'
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr (leadE_gcd_ne_one hp hd')]
      norm_num
    · intro hd'
      exact jacobiSym.sq_one (leadE_gcd_eq_one hp hd')
  · intro p hp h1 u v _ _ huv
    have : Fact p.Prime := ⟨hp⟩
    have hp7 : 7 ≤ p := leadE_seven_le p h1
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hnm : leadE_nm (⟨u, v⟩ : leadE_Eis) = (p : ℤ) := by
      rw [leadE_nm_mk]
      exact huv
    have hpar : (p : ℤ) % 2 = 1 := by omega
    unfold leadE_kappaA
    rw [hnm, if_pos hpar, Int.toNat_natCast]
    constructor
    · intro hd'
      have : NeZero p := ⟨hp.ne_zero⟩
      exact jacobiSym.eq_zero_iff_not_coprime.mpr (leadE_gcd_ne_one hp hd')
    · intro hd'
      exact ⟨jacobiSym.sq_one (leadE_gcd_eq_one hp hd'), leadE_jacobi_prime p d⟩

lemma leadE_kappaA_neg_two (d : ℤ) : leadE_kappaA d (-((2 : ℕ) : leadE_Eis)) = 0 := by
  have hnm : leadE_nm (-((2 : ℕ) : leadE_Eis)) = 4 := by
    rw [leadE_nm_neg, leadE_nm_natCast]
    norm_num
  unfold leadE_kappaA
  rw [hnm, if_neg (by norm_num)]

noncomputable def leadE_cubicPrime (q : ℕ) (α : leadE_Eis) : leadE_Eis :=
  if h : q.Prime then (if q = 3 then leadE_c3 α else @leadE_cq q ⟨h⟩ α) else 1

theorem leadE_cubic_cubicPrime (q : ℕ) (hq : q.Prime) :
    leadE_Cubic (q : ℤ) (leadE_cubicPrime q) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq3 : q = 3
  · have e : leadE_cubicPrime q = leadE_c3 := by
      funext α
      unfold leadE_cubicPrime
      rw [dif_pos hq, if_pos hq3]
    rw [e, hq3]
    exact_mod_cast leadE_cubic_three
  · have e : leadE_cubicPrime q = leadE_cq q := by
      funext α
      unfold leadE_cubicPrime
      rw [dif_pos hq, if_neg hq3]
    rw [e]
    exact leadE_cubic_prime q hq3

noncomputable def leadE_cubicOfNat (n : ℕ) (α : leadE_Eis) : leadE_Eis :=
  n.factorization.prod fun q k ↦ leadE_cubicPrime q α ^ k

lemma leadE_cubicOfNat_one (α : leadE_Eis) : leadE_cubicOfNat 1 α = 1 := by
  unfold leadE_cubicOfNat
  rw [Nat.factorization_one, Finsupp.prod_zero_index]

lemma leadE_cubicOfNat_prime_mul {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (α : leadE_Eis) :
    leadE_cubicOfNat (p * n) α = leadE_cubicPrime p α * leadE_cubicOfNat n α := by
  unfold leadE_cubicOfNat
  have h1 : (Finsupp.single p 1 + n.factorization).prod (fun q k ↦ leadE_cubicPrime q α ^ k) =
      (Finsupp.single p 1).prod (fun q k ↦ leadE_cubicPrime q α ^ k) *
        n.factorization.prod (fun q k ↦ leadE_cubicPrime q α ^ k) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have h2 : (Finsupp.single p 1).prod (fun q k ↦ leadE_cubicPrime q α ^ k) =
      leadE_cubicPrime p α ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [Nat.factorization_mul hp.ne_zero hn, hp.factorization, h1, h2, pow_one]

theorem leadE_cubic_cubicNat (n : ℕ) (hn : n ≠ 0) : leadE_Cubic (n : ℤ) (leadE_cubicOfNat n) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one =>
    have e : leadE_cubicOfNat 1 = fun _ ↦ 1 := funext leadE_cubicOfNat_one
    rw [e]
    exact_mod_cast leadE_cubic_one
  | prime_mul p n hp ih =>
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [h0, mul_zero])
    have e : leadE_cubicOfNat (p * n) = fun α ↦ leadE_cubicPrime p α * leadE_cubicOfNat n α :=
      funext (leadE_cubicOfNat_prime_mul hp hn0)
    rw [e, Nat.cast_mul]
    exact leadE_cubic_mul (leadE_cubic_cubicPrime p hp) (ih hn0)

noncomputable def leadE_cubicOfInt (d : ℤ) (α : leadE_Eis) : leadE_Eis :=
  leadE_cubicOfNat d.natAbs α

theorem leadE_cubic_cubicInt (d : ℤ) (hd : d ≠ 0) : leadE_Cubic d (leadE_cubicOfInt d) := by
  have hnat := leadE_cubic_cubicNat d.natAbs (Int.natAbs_ne_zero.mpr hd)
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h2 := leadE_cubic_mul leadE_cubic_neg_one hnat
    have e2 : (-1 : ℤ) * (d.natAbs : ℤ) = d := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
      ring
    have e : (fun α : leadE_Eis ↦ (1 : leadE_Eis) * leadE_cubicOfNat d.natAbs α) =
        leadE_cubicOfInt d := by
      funext α
      rw [one_mul]
      rfl
    rw [e2, e] at h2
    exact h2
  · have e2 : (d.natAbs : ℤ) = d := by
      rw [Int.natCast_natAbs, abs_of_pos hpos]
    rw [e2] at hnat
    exact hnat

lemma leadE_c3_periodic (u v N : ℤ) (hN : (9 : ℤ) ∣ N) :
    leadE_c3 ⟨u + N, v⟩ = leadE_c3 ⟨u, v⟩ ∧ leadE_c3 ⟨u, v + N⟩ = leadE_c3 ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  unfold leadE_c3
  refine ⟨rfl, ?_⟩
  apply leadE_w_congr
  show (v + 9 * c) / 3 % 3 = v / 3 % 3
  omega

lemma leadE_cq_periodic' (q : ℕ) [Fact q.Prime] (u v N : ℤ) (hN : (q : ℤ) ∣ N) :
    leadE_cq q ⟨u + N, v⟩ = leadE_cq q ⟨u, v⟩ ∧ leadE_cq q ⟨u, v + N⟩ = leadE_cq q ⟨u, v⟩ := by
  obtain ⟨c, rfl⟩ := hN
  exact leadE_cq_periodic q u v c

lemma leadE_cubicPrime_periodic (q : ℕ) (u v N : ℤ) (hN : (9 * (q : ℤ)) ∣ N) :
    leadE_cubicPrime q ⟨u + N, v⟩ = leadE_cubicPrime q ⟨u, v⟩ ∧
      leadE_cubicPrime q ⟨u, v + N⟩ = leadE_cubicPrime q ⟨u, v⟩ := by
  have h9 : (9 : ℤ) ∣ N := (Dvd.intro _ rfl).trans hN
  have hq : (q : ℤ) ∣ N := (Dvd.intro_left _ rfl).trans hN
  unfold leadE_cubicPrime
  by_cases h : q.Prime
  · simp only [dif_pos h]
    by_cases hq3 : q = 3
    · simp only [if_pos hq3]
      exact leadE_c3_periodic u v N h9
    · simp only [if_neg hq3]
      exact @leadE_cq_periodic' q ⟨h⟩ u v N hq
  · simp only [dif_neg h]
    exact ⟨trivial, trivial⟩

lemma leadE_cubicOfNat_periodic (n : ℕ) (u v N : ℤ) (hN : (9 * (n : ℤ)) ∣ N) :
    leadE_cubicOfNat n ⟨u + N, v⟩ = leadE_cubicOfNat n ⟨u, v⟩ ∧
      leadE_cubicOfNat n ⟨u, v + N⟩ = leadE_cubicOfNat n ⟨u, v⟩ := by
  have hq : ∀ q ∈ n.factorization.support, (9 * (q : ℤ)) ∣ N := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact (mul_dvd_mul_left 9
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq))).trans hN
  unfold leadE_cubicOfNat
  constructor
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadE_cubicPrime_periodic q u v N (hq q hqs)).1]
  · refine Finsupp.prod_congr fun q hqs ↦ ?_
    rw [(leadE_cubicPrime_periodic q u v N (hq q hqs)).2]

lemma leadE_kappaA_periodic (d u v N : ℤ) (hN : ((4 * d.natAbs : ℕ) : ℤ) ∣ N) :
    leadE_kappaA d ⟨u + N, v⟩ = leadE_kappaA d ⟨u, v⟩ ∧
      leadE_kappaA d ⟨u, v + N⟩ = leadE_kappaA d ⟨u, v⟩ := by
  obtain ⟨k, rfl⟩ := hN
  have hn0 : ∀ z : leadE_Eis, 0 ≤ leadE_nm z := leadE_nm_nonneg
  constructor
  · unfold leadE_kappaA
    by_cases h1 : leadE_nm (⟨u, v⟩ : leadE_Eis) % 2 = 1
    · obtain ⟨h2, h3⟩ := leadE_jacobi_congr d (hn0 ⟨u + ((4 * d.natAbs : ℕ) : ℤ) * k, v⟩)
        (hn0 ⟨u, v⟩) h1 (k * (2 * u + ((4 * d.natAbs : ℕ) : ℤ) * k - v)) (by
          rw [leadE_nm_add_left]
          ring)
      rw [if_pos h1, if_pos h2, h3]
    · have h2 : ¬ leadE_nm (⟨u + ((4 * d.natAbs : ℕ) : ℤ) * k, v⟩ : leadE_Eis) % 2 = 1 := by
        rw [leadE_nm_add_left]
        push_cast
        have e : leadE_nm (⟨u, v⟩ : leadE_Eis) + 4 * |d| * k * (2 * u + 4 * |d| * k - v) =
            leadE_nm (⟨u, v⟩ : leadE_Eis) + 2 * (2 * |d| * k * (2 * u + 4 * |d| * k - v)) := by
          ring
        rw [e, Int.add_mul_emod_self_left]
        exact h1
      rw [if_neg h1, if_neg h2]
  · unfold leadE_kappaA
    by_cases h1 : leadE_nm (⟨u, v⟩ : leadE_Eis) % 2 = 1
    · obtain ⟨h2, h3⟩ := leadE_jacobi_congr d (hn0 ⟨u, v + ((4 * d.natAbs : ℕ) : ℤ) * k⟩)
        (hn0 ⟨u, v⟩) h1 (k * (2 * v + ((4 * d.natAbs : ℕ) : ℤ) * k - u)) (by
          rw [leadE_nm_add_right]
          ring)
      rw [if_pos h1, if_pos h2, h3]
    · have h2 : ¬ leadE_nm (⟨u, v + ((4 * d.natAbs : ℕ) : ℤ) * k⟩ : leadE_Eis) % 2 = 1 := by
        rw [leadE_nm_add_right]
        push_cast
        have e : leadE_nm (⟨u, v⟩ : leadE_Eis) + 4 * |d| * k * (2 * v + 4 * |d| * k - u) =
            leadE_nm (⟨u, v⟩ : leadE_Eis) + 2 * (2 * |d| * k * (2 * v + 4 * |d| * k - u)) := by
          ring
        rw [e, Int.add_mul_emod_self_left]
        exact h1
      rw [if_neg h1, if_neg h2]

end OMAJ0

namespace OMAStepA

open OMAJ0

noncomputable def omegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

lemma omegaC_mul_self : omegaC * omegaC = -1 - omegaC := by
  unfold omegaC
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 4 : ℂ) * (Complex.I * Complex.I) * h3 + (3 / 4 : ℂ) * hI

noncomputable def toC : leadE_Eis →+* ℂ := leadE_hom omegaC omegaC_mul_self

lemma toC_apply (z : leadE_Eis) : toC z = (z.re : ℂ) + (z.im : ℂ) * omegaC := rfl

def IsU (u : leadE_Eis) : Prop :=
  u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, -1⟩ ∨ u = ⟨1, 1⟩

lemma isU_neg {u : leadE_Eis} (hu : IsU u) : IsU (-u) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold IsU <;> decide

lemma isU_star_mul {u : leadE_Eis} (hu : IsU u) : star u * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU_mul_star {u : leadE_Eis} (hu : IsU u) : u * star u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma isU_nm {u : leadE_Eis} (hu : IsU u) : leadE_nm u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def unitOf (r s : ℤ) : leadE_Eis :=
  if r = 1 ∧ s = 0 then 1
  else if r = 2 ∧ s = 0 then -1
  else if r = 0 ∧ s = 1 then ⟨0, 1⟩
  else if r = 0 ∧ s = 2 then ⟨0, -1⟩
  else if r = 2 ∧ s = 2 then ⟨-1, -1⟩
  else if r = 1 ∧ s = 1 then ⟨1, 1⟩
  else 0

def unitPart (z : leadE_Eis) : leadE_Eis := unitOf (z.re % 3) (z.im % 3)

lemma unitPart_zero {z : leadE_Eis} (h : (z.re + z.im) % 3 = 0) : unitPart z = 0 := by
  unfold unitPart unitOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma unitPart_unit_mul {u α : leadE_Eis} (hu : IsU u) (h1 : α.re % 3 = 1)
    (h2 : α.im % 3 = 0) : unitPart (u * α) = u := by
  unfold unitPart unitOf
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul, if_pos ⟨h1, h2⟩]
  · rw [neg_one_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, if_neg (by omega),
      if_pos (by omega)]
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]

lemma unitPart_spec {z : leadE_Eis} (h : (z.re + z.im) % 3 ≠ 0) :
    IsU (unitPart z) ∧ (star (unitPart z) * z).re % 3 = 1 ∧
      (star (unitPart z) * z).im % 3 = 0 := by
  unfold unitPart unitOf
  by_cases c1 : z.re % 3 = 1 ∧ z.im % 3 = 0
  · rw [if_pos c1, star_one, one_mul]
    exact ⟨Or.inl rfl, c1.1, c1.2⟩
  rw [if_neg c1]
  by_cases c2 : z.re % 3 = 2 ∧ z.im % 3 = 0
  · rw [if_pos c2, star_neg, star_one, neg_one_mul, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.im_neg]
    exact ⟨Or.inr (Or.inl rfl), by omega, by omega⟩
  rw [if_neg c2]
  by_cases c3 : z.re % 3 = 0 ∧ z.im % 3 = 1
  · rw [if_pos c3]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
  rw [if_neg c3]
  by_cases c4 : z.re % 3 = 0 ∧ z.im % 3 = 2
  · rw [if_pos c4]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega⟩
  rw [if_neg c4]
  by_cases c5 : z.re % 3 = 2 ∧ z.im % 3 = 2
  · rw [if_pos c5]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega, by omega⟩
  rw [if_neg c5]
  by_cases c6 : z.re % 3 = 1 ∧ z.im % 3 = 1
  · rw [if_pos c6]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by omega, by omega⟩
  exfalso
  omega

lemma exists_unit_mul {z : leadE_Eis} (h : (z.re + z.im) % 3 ≠ 0) :
    ∃ u α : leadE_Eis, IsU u ∧ α.re % 3 = 1 ∧ α.im % 3 = 0 ∧ z = u * α := by
  obtain ⟨hu, h1, h2⟩ := unitPart_spec h
  refine ⟨unitPart z, star (unitPart z) * z, hu, h1, h2, ?_⟩
  rw [← mul_assoc, isU_mul_star hu, one_mul]

def chiZ (ε : leadE_Eis → leadE_Eis) (z : leadE_Eis) : leadE_Eis :=
  star (unitPart z) * ε (star (unitPart z) * z)

lemma chiZ_zero (ε : leadE_Eis → leadE_Eis) {z : leadE_Eis} (h : (z.re + z.im) % 3 = 0) :
    chiZ ε z = 0 := by
  unfold chiZ
  rw [unitPart_zero h, star_zero, zero_mul]

lemma chiZ_unit_mul (ε : leadE_Eis → leadE_Eis) {u α : leadE_Eis} (hu : IsU u)
    (h1 : α.re % 3 = 1) (h2 : α.im % 3 = 0) : chiZ ε (u * α) = star u * ε α := by
  unfold chiZ
  rw [unitPart_unit_mul hu h1 h2, ← mul_assoc, isU_star_mul hu, one_mul]

lemma chiZ_periodic {ε : leadE_Eis → leadE_Eis} {m : ℕ} (h3 : 3 ∣ m)
    (hper : ∀ x y k : ℤ, ε ⟨x + m * k, y⟩ = ε ⟨x, y⟩ ∧ ε ⟨x, y + m * k⟩ = ε ⟨x, y⟩)
    (x y s t : ℤ) : chiZ ε ⟨x + m * s, y + m * t⟩ = chiZ ε ⟨x, y⟩ := by
  obtain ⟨c, hc⟩ := h3
  have hmc : (m : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
  have key : ∀ a b s' t' : ℤ, ε ⟨a + (m : ℤ) * s', b + (m : ℤ) * t'⟩ = ε ⟨a, b⟩ :=
    fun a b s' t' ↦ by rw [(hper _ _ s').1, (hper _ _ t').2]
  have hu : unitPart ⟨x + m * s, y + m * t⟩ = unitPart ⟨x, y⟩ := by
    have e1 : (x + (m : ℤ) * s) % 3 = x % 3 := by
      rw [hmc, mul_assoc]
      omega
    have e2 : (y + (m : ℤ) * t) % 3 = y % 3 := by
      rw [hmc, mul_assoc]
      omega
    show unitOf ((x + (m : ℤ) * s) % 3) ((y + (m : ℤ) * t) % 3) = unitOf (x % 3) (y % 3)
    rw [e1, e2]
  unfold chiZ
  rw [hu]
  congr 1
  generalize star (unitPart ⟨x, y⟩) = v
  have hz : v * ⟨x + m * s, y + m * t⟩ = ⟨(v * ⟨x, y⟩).re + (m : ℤ) * (v * ⟨s, t⟩).re,
      (v * ⟨x, y⟩).im + (m : ℤ) * (v * ⟨s, t⟩).im⟩ := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_mul]
      ring
    · simp only [QuadraticAlgebra.im_mul]
      ring
  rw [hz, key, QuadraticAlgebra.mk_eta]

lemma chiZ_intCast_mul {d0 : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d0 ε) {d : ℤ}
    (hd3 : d % 3 ≠ 0) (hd1 : ε (d : leadE_Eis) = 1) (hd2 : ε ((-d : ℤ) : leadE_Eis) = 1)
    (x y : ℤ) :
    chiZ ε ⟨d * x, d * y⟩ = (if d % 3 = 1 then 1 else -1) * chiZ ε ⟨x, y⟩ := by
  by_cases hz : (x + y) % 3 = 0
  · rw [chiZ_zero ε (z := ⟨x, y⟩) hz, mul_zero]
    apply chiZ_zero
    obtain ⟨t, ht⟩ : ∃ t, x + y = 3 * t := ⟨(x + y) / 3, by omega⟩
    show (d * x + d * y) % 3 = 0
    have e : d * x + d * y = 3 * (d * t) := by linear_combination d * ht
    rw [e]
    exact Int.mul_emod_right 3 _
  · obtain ⟨u, α, hu, h1, h2, hzu⟩ := exists_unit_mul (z := ⟨x, y⟩) hz
    have e0 : (⟨d * x, d * y⟩ : leadE_Eis) = (d : leadE_Eis) * ⟨x, y⟩ := by
      refine QuadraticAlgebra.ext ?_ ?_
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast, Int.cast_id]
        ring
    have hmem : ∀ k : ℤ, k % 3 = 1 → ((k : leadE_Eis) * α).re % 3 = 1 ∧
        ((k : leadE_Eis) * α).im % 3 = 0 := by
      intro k hk
      have hS := leadE_mod_mul (a := k) (b := 0) (c := α.re) (d := α.im) hk rfl h1 h2
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, Int.cast_id]
      exact hS
    have hk1 : ∀ k : ℤ, k % 3 = 1 → (k : leadE_Eis).re % 3 = 1 ∧ (k : leadE_Eis).im % 3 = 0 := by
      intro k hk
      rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id]
      exact ⟨hk, rfl⟩
    rw [e0, hzu]
    by_cases hd : d % 3 = 1
    · rw [if_pos hd, one_mul]
      have e1 : (d : leadE_Eis) * (u * α) = u * ((d : leadE_Eis) * α) := by ring
      rw [e1, chiZ_unit_mul ε hu (hmem d hd).1 (hmem d hd).2, chiZ_unit_mul ε hu h1 h2,
        hε.mul (d : leadE_Eis) α (hk1 d hd).1 (hk1 d hd).2 h1 h2, hd1, one_mul]
    · have hd' : (-d) % 3 = 1 := by omega
      rw [if_neg hd, neg_one_mul]
      have e1 : (d : leadE_Eis) * (u * α) = (-u) * (((-d : ℤ) : leadE_Eis) * α) := by
        push_cast
        ring
      rw [e1, chiZ_unit_mul ε (isU_neg hu) (hmem (-d) hd').1 (hmem (-d) hd').2,
        chiZ_unit_mul ε hu h1 h2,
        hε.mul ((-d : ℤ) : leadE_Eis) α (hk1 (-d) hd').1 (hk1 (-d) hd').2 h1 h2, hd2, one_mul,
        star_neg, neg_mul]

noncomputable def phi (ε : leadE_Eis → leadE_Eis) (x y : ℤ) : ℂ := toC (chiZ ε ⟨x, y⟩)

lemma tsum_phi (ε : leadE_Eis → leadE_Eis) (n : ℕ) :
    (∑' v : ℤ × ℤ, if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
        phi ε v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2))
      else 0) = 6 * toC (leadE_Sum (leadE_psi ε) n) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset leadE_Eis,
      U = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩} := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ U ↔ IsU u := by
    intro u
    rw [hU]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hcard : U.card = 6 := by
    rw [hU]
    decide
  have hterm : ∀ z : leadE_Eis, (if z.re ^ 2 - z.re * z.im + z.im ^ 2 = (n : ℤ) then
      phi ε z.re z.im * ((z.re : ℂ) + (z.im : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2))
      else 0) = if leadE_nm z = (n : ℤ) then toC (chiZ ε z * z) else 0 := by
    intro z
    have e : phi ε z.re z.im = toC (chiZ ε z) := by
      unfold phi
      rw [QuadraticAlgebra.mk_eta]
    rw [e, map_mul]
    rfl
  have hsupp : ∀ v ∉ (U ×ˢ leadE_Set n).image
      (fun p : leadE_Eis × leadE_Eis ↦ ((p.1 * p.2).re, (p.1 * p.2).im)),
      (if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
        phi ε v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2))
      else 0) = 0 := by
    intro v hv
    have h := hterm ⟨v.1, v.2⟩
    rw [h]
    by_cases hn : leadE_nm (⟨v.1, v.2⟩ : leadE_Eis) = (n : ℤ)
    · rw [if_pos hn]
      by_cases hp : (v.1 + v.2) % 3 = 0
      · rw [chiZ_zero ε (z := ⟨v.1, v.2⟩) hp, zero_mul, map_zero]
      · exfalso
        obtain ⟨u, α, hu, h1, h2, hz⟩ := exists_unit_mul (z := ⟨v.1, v.2⟩) hp
        apply hv
        rw [Finset.mem_image]
        refine ⟨(u, α), Finset.mem_product.mpr ⟨(hUmem u).mpr hu,
          leadE_mem_set.mpr ⟨?_, h1, h2⟩⟩, ?_⟩
        · rw [hz, leadE_nm_mul, isU_nm hu, one_mul] at hn
          exact hn
        · show ((u * α).re, (u * α).im) = v
          rw [← hz]
    · rw [if_neg hn]
  have hinj : Set.InjOn (fun p : leadE_Eis × leadE_Eis ↦ ((p.1 * p.2).re, (p.1 * p.2).im))
      ((U ×ˢ leadE_Set n : Finset (leadE_Eis × leadE_Eis)) :
        Set (leadE_Eis × leadE_Eis)) := by
    rintro ⟨u, α⟩ hp ⟨u', α'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hα := leadE_mem_set.mp hp.2
    have hα' := leadE_mem_set.mp hp'.2
    have hu := (hUmem u).mp hp.1
    have hu' := (hUmem u').mp hp'.1
    have he' : u * α = u' * α' :=
      QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
    have e1 : u = u' := by
      rw [← unitPart_unit_mul hu hα.2.1 hα.2.2, he', unitPart_unit_mul hu' hα'.2.1 hα'.2.2]
    subst e1
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h0 := isU_nm hu
      rw [leadE_nm_zero] at h0
      exact zero_ne_one h0
    exact Prod.ext rfl (mul_left_cancel₀ hu0 he')
  have hinner : ∀ u ∈ U, ∑ α ∈ leadE_Set n,
      (if (u * α).re ^ 2 - (u * α).re * (u * α).im + (u * α).im ^ 2 = (n : ℤ) then
        phi ε (u * α).re (u * α).im * (((u * α).re : ℂ) + ((u * α).im : ℂ) *
          ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) else 0) =
      toC (leadE_Sum (leadE_psi ε) n) := by
    intro u hu
    have hu' := (hUmem u).mp hu
    unfold leadE_Sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα' := leadE_mem_set.mp hα
    rw [hterm (u * α), if_pos (by rw [leadE_nm_mul, isU_nm hu', one_mul]; exact hα'.1),
      chiZ_unit_mul ε hu' hα'.2.1 hα'.2.2]
    congr 1
    unfold leadE_psi
    linear_combination (ε α * α) * isU_star_mul hu'
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

lemma tsum_div_six {d : ℤ} {ε : leadE_Eis → leadE_Eis} (hε : leadE_Good d ε) (n : ℕ) :
    (∑' v : ℤ × ℤ, if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
        phi ε v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2))
      else 0) / 6 = ((leadE_coeff ε n : ℤ) : ℂ) := by
  rw [tsum_phi ε n, mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0), toC_apply,
    leadE_sum_im (leadE_isTwist hε)]
  unfold leadE_coeff
  simp

noncomputable def epsA (d : ℤ) (α : leadE_Eis) : leadE_Eis :=
  ((leadE_kappaA d α : ℤ) : leadE_Eis) * leadE_cubicOfInt d α

lemma good_epsA (d : ℤ) (hd : d ≠ 0) : leadE_Good d (epsA d) :=
  leadE_good_of_quad_cubic (leadE_quad_kappaA d hd) (leadE_cubic_cubicInt d hd)

lemma epsA_periodic (d x y k : ℤ) :
    epsA d ⟨x + ((36 * d.natAbs : ℕ) : ℤ) * k, y⟩ = epsA d ⟨x, y⟩ ∧
      epsA d ⟨x, y + ((36 * d.natAbs : ℕ) : ℤ) * k⟩ = epsA d ⟨x, y⟩ := by
  have h1 : ((4 * d.natAbs : ℕ) : ℤ) ∣ ((36 * d.natAbs : ℕ) : ℤ) * k :=
    ⟨9 * k, by push_cast; ring⟩
  have h2 : (9 * ((d.natAbs : ℕ) : ℤ)) ∣ ((36 * d.natAbs : ℕ) : ℤ) * k :=
    ⟨4 * k, by push_cast; ring⟩
  obtain ⟨a1, a2⟩ := leadE_kappaA_periodic d x y _ h1
  obtain ⟨b1, b2⟩ := leadE_cubicOfNat_periodic d.natAbs x y _ h2
  unfold epsA leadE_cubicOfInt
  exact ⟨by rw [a1, b1], by rw [a2, b2]⟩

lemma kappaA_intCast (d : ℤ) {n : ℤ} (hn : IsCoprime n d) (hodd : n % 2 = 1) :
    leadE_kappaA d (n : leadE_Eis) = 1 := by
  unfold leadE_kappaA
  rw [leadE_nm_intCast]
  have hsq : n ^ 2 % 2 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have e : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [e]
    omega
  have e : (n ^ 2).toNat = n.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (sq_nonneg n)]
    push_cast
    exact (sq_abs n).symm
  rw [if_pos hsq, e, jacobiSym.pow_right]
  apply jacobiSym.sq_one
  have h1 : IsCoprime d ((n.natAbs : ℕ) : ℤ) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
      exact hn.symm
    · have h2 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
      rw [h2]
      exact hn.symm.neg_right
  exact Int.isCoprime_iff_gcd_eq_one.mp h1

lemma cubicPrime_intCast (q : ℕ) {n : ℤ} (hn : q.Prime → ¬ (q : ℤ) ∣ n) :
    leadE_cubicPrime q (n : leadE_Eis) = 1 := by
  unfold leadE_cubicPrime
  by_cases h : q.Prime
  · rw [dif_pos h]
    by_cases hq3 : q = 3
    · rw [if_pos hq3]
      unfold leadE_c3
      rw [QuadraticAlgebra.im_intCast]
      decide
    · rw [if_neg hq3]
      exact @leadE_cq_intCast q ⟨h⟩ hq3 n (hn h)
  · rw [dif_neg h]

lemma cubicOfNat_intCast (N : ℕ) {n : ℤ} (hn : ∀ q : ℕ, q.Prime → q ∣ N → ¬ (q : ℤ) ∣ n) :
    leadE_cubicOfNat N (n : leadE_Eis) = 1 := by
  unfold leadE_cubicOfNat
  refine Finset.prod_eq_one fun q hq ↦ ?_
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqN := Nat.dvd_of_mem_primeFactors hq
  show leadE_cubicPrime q (n : leadE_Eis) ^ (N.factorization q) = 1
  rw [cubicPrime_intCast q (fun _ ↦ hn q hqp hqN), one_pow]

lemma epsA_intCast (d : ℤ) {n : ℤ} (hn : IsCoprime n d) (hodd : n % 2 = 1) :
    epsA d (n : leadE_Eis) = 1 := by
  unfold epsA leadE_cubicOfInt
  rw [kappaA_intCast d hn hodd, cubicOfNat_intCast d.natAbs, Int.cast_one, one_mul]
  intro q hq hqd hqn
  have hqd' : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqd
  have h1 := hn.isUnit_of_dvd' hqn hqd'
  rw [Int.isUnit_iff] at h1
  have h2 := hq.one_lt
  omega

lemma epsA_neg_two (d : ℤ) : epsA d (-((2 : ℕ) : leadE_Eis)) = 0 := by
  unfold epsA
  rw [leadE_kappaA_neg_two, Int.cast_zero, zero_mul]

theorem main_of_theta
    (theta : ∀ (m : ℕ), 0 < m → 3 ∣ m → ∀ φ : ℤ → ℤ → ℂ,
      (∀ x y : ℤ, φ (x + m) y = φ x y ∧ φ x (y + m) = φ x y) →
      (∀ d x y : ℤ, IsCoprime d (m : ℤ) →
        φ (d * x) (d * y) = (if d % 3 = 1 then 1 else -1) * φ x y) →
      ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' v : ℤ × ℤ, if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
              φ v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2))
            else 0) / 6) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro B hB
  have hd : (4 * B : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hB
  have hε := good_epsA (4 * B) hd
  have hnat : 0 < (4 * B).natAbs := Int.natAbs_pos.mpr hd
  have hper := epsA_periodic (4 * B)
  have h3m : 3 ∣ 36 * (4 * B).natAbs := ⟨12 * (4 * B).natAbs, by ring⟩
  have hcop : ∀ n : ℤ, IsCoprime n ((36 * (4 * B).natAbs : ℕ) : ℤ) →
      IsCoprime n (4 * B) ∧ n % 2 = 1 ∧ n % 3 ≠ 0 := by
    intro n hn
    have hn' : IsCoprime n ((36 : ℤ) * ((4 * B).natAbs : ℤ)) := by exact_mod_cast hn
    have h36 := IsCoprime.of_mul_right_left hn'
    have habs := IsCoprime.of_mul_right_right hn'
    refine ⟨?_, ?_, ?_⟩
    · rcases Int.natAbs_eq (4 * B) with h | h
      · rw [h]
        exact habs
      · rw [h]
        exact habs.neg_right
    · by_contra h2
      have h2' : (2 : ℤ) ∣ n := by omega
      have hu := h36.isUnit_of_dvd' h2' (by norm_num : (2 : ℤ) ∣ 36)
      rw [Int.isUnit_iff] at hu
      omega
    · intro h3
      have h3' : (3 : ℤ) ∣ n := by omega
      have hu := h36.isUnit_of_dvd' h3' (by norm_num : (3 : ℤ) ∣ 36)
      rw [Int.isUnit_iff] at hu
      omega
  have hP : ∀ x y : ℤ,
      phi (epsA (4 * B)) (x + ((36 * (4 * B).natAbs : ℕ) : ℤ)) y = phi (epsA (4 * B)) x y ∧
      phi (epsA (4 * B)) x (y + ((36 * (4 * B).natAbs : ℕ) : ℤ)) = phi (epsA (4 * B)) x y := by
    intro x y
    have h1 := chiZ_periodic h3m hper x y 1 0
    have h2 := chiZ_periodic h3m hper x y 0 1
    rw [mul_one, mul_zero, add_zero] at h1 h2
    unfold phi
    exact ⟨by rw [h1], by rw [h2]⟩
  have hD : ∀ d x y : ℤ, IsCoprime d ((36 * (4 * B).natAbs : ℕ) : ℤ) →
      phi (epsA (4 * B)) (d * x) (d * y) =
        (if d % 3 = 1 then 1 else -1) * phi (epsA (4 * B)) x y := by
    intro d x y hdm
    obtain ⟨hc, hodd, h3⟩ := hcop d hdm
    unfold phi
    rw [chiZ_intCast_mul hε h3 (epsA_intCast _ hc hodd) (epsA_intCast _ hc.neg_left (by omega))
      x y, map_mul]
    split_ifs <;> simp
  obtain ⟨N, hN, hprimes, f, hf⟩ := theta (36 * (4 * B).natAbs) (by omega) h3m
    (phi (epsA (4 * B))) hP hD
  refine ⟨⟨0, 0, 0, 0, B⟩, ⟨1, one_smul _ _⟩, N, hN, f, ?_⟩
  intro a
  have ha : ∀ n : ℕ, a n = ((leadE_coeff (epsA (4 * B)) n : ℤ) : ℂ) :=
    fun n ↦ (hf n).trans (tsum_div_six hε n)
  have hpm : ∀ p : ℕ, p.Prime → ¬ p ∣ N → p ≠ 2 ∧ p ≠ 3 ∧ ¬ (p : ℤ) ∣ 4 * B := by
    intro p hp hpN
    have hpm : ¬ p ∣ 36 * (4 * B).natAbs := fun h ↦ hpN ((hprimes p hp).mpr h)
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hpm (Dvd.dvd.mul_right (by norm_num) _)
    · rintro rfl
      exact hpm (Dvd.dvd.mul_right (by norm_num) _)
    · intro h
      exact hpm (Dvd.dvd.mul_left (Int.natCast_dvd.mp h) _)
  have hzero : ∀ p : ℕ, p.Prime → p ∣ N → ∀ k : ℕ,
      leadE_coeff (epsA (4 * B)) (p ^ (k + 1)) = 0 := by
    intro p hp hpN k
    have hpm : p ∣ 36 * (4 * B).natAbs := (hprimes p hp).mp hpN
    by_cases hp2 : p = 2
    · subst hp2
      exact leadE_coeff_inert_pow_of_zero hε Nat.prime_two (by norm_num) (epsA_neg_two _) k
    by_cases hp3 : p = 3
    · subst hp3
      exact leadE_coeff_three_pow _ k
    have hpd : (p : ℤ) ∣ 4 * B := by
      rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
      · exfalso
        have h36 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
        rw [h36] at h
        rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h'))
      · exact Int.natCast_dvd.mpr h
    rcases leadE_mod_three hp hp3 with h1 | h2
    · exact leadE_coeff_split_pow_of_dvd hε hp h1 hpd k
    · exact leadE_coeff_inert_pow_of_zero hε hp h2 ((hε.inert p hp h2 hp2).1 hpd) k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha, leadE_coeff_one hε, Int.cast_one]
  · intro m n hmn
    rw [ha, ha, ha, leadE_coeff_mul hε hmn, Int.cast_mul]
  · intro p r hp hpN
    obtain ⟨hp2, hp3, hpd⟩ := hpm p hp hpN
    have hrec : leadE_coeff (epsA (4 * B)) (p ^ (r + 2)) =
        leadE_coeff (epsA (4 * B)) p * leadE_coeff (epsA (4 * B)) (p ^ (r + 1)) -
          (p : ℤ) * leadE_coeff (epsA (4 * B)) (p ^ r) := by
      rcases leadE_mod_three hp hp3 with h1 | h2
      · exact leadE_coeff_split_pow hε hp h1 hpd r
      · exact leadE_coeff_inert_pow_of_one hε hp h2 ((hε.inert p hp h2 hp2).2 hpd) r
    rw [ha, ha, ha, ha, hrec]
    push_cast
    ring
  · intro p r hp hpN
    rw [ha, ha, ha, hzero p hp hpN (r + 1), hzero p hp hpN r]
    simp
  · intro p hp _ hpN
    obtain ⟨hp2, hp3, hpd⟩ := hpm p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    have hpB : ¬ (p : ℤ) ∣ B := fun h ↦ hpd (Dvd.dvd.mul_left h 4)
    have hb0 : (B : ZMod p) ≠ 0 := fun h0 ↦
      hpB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h0)
    rw [ha, Nat.card_zmod]
    congr 1
    rcases leadE_mod_three hp hp3 with h1 | h2
    · obtain ⟨u, v, hu, hv, huv⟩ := leadE_exists_rep hp h1
      obtain ⟨hunit, hres⟩ := (hε.split p hp h1 u v hu hv huv).2 hpd
      have hxy : (epsA (4 * B) ⟨u, v⟩).re ^ 2 -
          (epsA (4 * B) ⟨u, v⟩).re * (epsA (4 * B) ⟨u, v⟩).im +
          (epsA (4 * B) ⟨u, v⟩).im ^ 2 = 1 := by
        rw [leadE_mul_star] at hunit
        have h3 := congrArg QuadraticAlgebra.re hunit
        rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one, Int.cast_id] at h3
        exact h3
      rw [leadE_coeff_prime_one hε hp hu hv huv]
      exact (leadE_trace_eq p h1 B hb0 u v hu hv huv _ _ hxy hres).symm
    · rw [leadE_trace_inert p h2 hp2 B hb0, leadE_coeff_inert _ h2]
      ring

end OMAStepA

/- Part 2: the theta series is a cusp form. -/

namespace OMAStepE

/-!
# The theta series of a weight on the Eisenstein integers is a cusp form of weight two

The point `(x, y)` of `ℤ²` stands for `x + y ω`, `ω = (-1 + √-3) / 2`, of norm
`x² - x y + y²`. For a weight `φ : ℤ → ℤ → ℂ` of period `m` such that
`φ (d x) (d y) = (d | 3) φ x y` for the rational integers `d` prime to `m`, the function
`f(τ) = (1/6) ∑ φ(x, y) (x + y ω) exp(2 π i (x² - x y + y²) τ)` is a cusp form of weight `2` for
`Γ₀(3 m²)` with the expected coefficients (`theta_eisenstein_level`, `theta_eisenstein`).

Structure of the proof:

* Stage 1 (`inversion_char`): inversion formula with characteristic for the rectangular lattice
  `ℤ + ℤ √-3`, from the functional equations of the two-variable theta function of Mathlib and
  of its derivative at the two scales `w` and `3 w`.
* Stage 2 (`class_inversion`, `Th_inversion`): the hexagonal lattice is the union of two cosets
  of the rectangular one; for a weight `w` of period `M`,
  `Th w σ = -1 / (3 M³ σ²) * Th (fun x y => FT M w (-y) x) (-1 / (3 M² σ))`, where `FT M w` is
  the finite Fourier transform of `w`.
* Stage 3 (`FT_twist`, `QE_eq_GS`): the Fourier transform of `φ` twisted by a quadratic
  exponential of coprime modulus `d` (Chinese remainder theorem, completion of the square with
  the polar form of the norm), and the hexagonal Gauss sum as a product of two quadratic Gauss
  sums.
* Stage 4 (`QE_prime`): the hexagonal Gauss sum modulo a prime `p > 3` is `(p | 3) p` (Gauss
  sums of Mathlib and quadratic reciprocity for `-3`).
* Stage 5 (`Th_transform`, `Th_cusp`): `Th φ ((a τ + b) / (c τ + d)) = (c τ + d)² Th φ τ` for
  `3 m² ∣ c`, `d > 0`, given the Gauss sum modulo `d`, and exponential decay of
  `(c τ + d)⁻² Th φ ((a τ + b) / (c τ + d))` for every integral matrix of determinant one.
* Stage 6 (`cuspTh`, `hasSum_coeffTh`): the cusp form and its `q`-expansion; in `fTh_slash` a
  translation makes the lower right entry of the matrix a prime `p > 3` (primes in arithmetic
  progressions), so that only prime moduli are needed in Stage 4.
-/

open Complex Real

/-! ## Stage 1: inversion formula with characteristic, two scales -/

/-- The series of the Gaussians shifted by `a`. -/
lemma hasSum_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w) := by
  have h := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The series of the Gaussians shifted by `a`, with a linear factor. -/
lemma hasSum_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + a) * cexp (π * I * ((n : ℂ) + a) ^ 2 * w))
      (cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w)) := by
  have h1 := (hasSum_jacobiTheta₂'_term (a * w) hw).div_const (2 * π * I)
  have h0 := (hasSum_jacobiTheta₂_term (a * w) hw).mul_left a
  have h := (h1.add h0).mul_left (cexp (π * I * a ^ 2 * w))
  refine h.congr_fun fun n => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  have e : cexp (π * I * ((n : ℂ) + a) ^ 2 * w) =
      cexp (π * I * a ^ 2 * w) * cexp (2 * π * I * n * (a * w) + π * I * n ^ 2 * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- The dual series. -/
lemma hasSum_Q0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂ a w) :=
  hasSum_jacobiTheta₂_term a hw

/-- The dual series with a linear factor. -/
lemma hasSum_Q1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℤ => (k : ℂ) * cexp (2 * π * I * k * a + π * I * (k : ℂ) ^ 2 * w))
      (jacobiTheta₂' a w / (2 * π * I)) := by
  have h1 := (hasSum_jacobiTheta₂'_term a hw).div_const (2 * π * I)
  refine h1.congr_fun fun k => ?_
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at hw

lemma im_neg_one_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr (ne_zero_of_im_pos hw))

/-- Functional equation, without linear factor. -/
lemma fe_P0 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) * jacobiTheta₂ (a * w) w =
      1 / (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ a (-1 / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  rw [jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Functional equation, with linear factor. -/
lemma fe_P1 (a : ℂ) {w : ℂ} (hw : 0 < w.im) :
    cexp (π * I * a ^ 2 * w) *
        (jacobiTheta₂' (a * w) w / (2 * π * I) + a * jacobiTheta₂ (a * w) w) =
      1 / (-I * w) ^ (1 / 2 : ℂ) * (1 / w) * (jacobiTheta₂' a (-1 / w) / (2 * π * I)) := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (2 * (π : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [jacobiTheta₂'_functional_equation (a * w) w, jacobiTheta₂_functional_equation (a * w) w]
  have e1 : a * w / w = a := by field_simp
  have e2 : -π * I * (a * w) ^ 2 / w = -(π * I * a ^ 2 * w) := by field_simp
  rw [e1, e2, Complex.exp_neg]
  have hne : cexp (π * I * a ^ 2 * w) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma sqrt_mul_sqrt {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * w) ^ (1 / 2 : ℂ) = -I * w := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  rw [← Complex.cpow_add _ _ h]
  norm_num

/-- The square root of three, as a complex number. -/
noncomputable def r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

lemma r3_sq : r3 ^ 2 = 3 := by
  unfold r3
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma r3_ne_zero : r3 ≠ 0 := by
  intro h
  have h1 := r3_sq
  rw [h] at h1
  norm_num at h1

lemma three_mul_cpow_half {x : ℂ} (hx : x ≠ 0) :
    (((3 : ℝ) : ℂ) * x) ^ (1 / 2 : ℂ) = r3 * x ^ (1 / 2 : ℂ) := by
  have h3 : ((3 : ℝ) : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h3 hx), Complex.log_ofReal_mul (by norm_num) hx,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hx]
  congr 1
  unfold r3
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num), Complex.cpow_def_of_ne_zero h3,
    Complex.ofReal_log (by norm_num)]
  push_cast
  rfl

lemma sqrt_mul_sqrt3 {w : ℂ} (hw : 0 < w.im) :
    (-I * w) ^ (1 / 2 : ℂ) * (-I * (3 * w)) ^ (1 / 2 : ℂ) = r3 * (-I * w) := by
  have h : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_im_pos hw)
  have e : -I * (3 * w) = ((3 : ℝ) : ℂ) * (-I * w) := by push_cast; ring
  rw [e, three_mul_cpow_half h, mul_left_comm, sqrt_mul_sqrt hw]

lemma im_three_mul_pos {w : ℂ} (hw : 0 < w.im) : 0 < (3 * w).im := by
  have e : 3 * w = ((3 : ℝ) : ℂ) * w := by push_cast; ring
  rw [e, Complex.im_ofReal_mul]
  positivity

/-- The dual side of the inversion formula. -/
lemma inversion_R (a₁ a₂ β : ℂ) {u₁ u₂ : ℂ} (h₁ : 0 < u₁.im) (h₂ : 0 < u₂.im) :
    HasSum (fun p : ℤ × ℤ => ((p.1 : ℂ) + β * (p.2 : ℂ)) *
        cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
          π * I * (p.1 : ℂ) ^ 2 * u₁ + π * I * (p.2 : ℂ) ^ 2 * u₂))
      (jacobiTheta₂' a₁ u₁ / (2 * π * I) * jacobiTheta₂ a₂ u₂ +
          β * (jacobiTheta₂ a₁ u₁ * (jacobiTheta₂' a₂ u₂ / (2 * π * I)))) := by
  have q0₁ := hasSum_Q0 a₁ h₁
  have q0₂ := hasSum_Q0 a₂ h₂
  have q1₁ := hasSum_Q1 a₁ h₁
  have q1₂ := hasSum_Q1 a₂ h₂
  have n0₁ := q0₁.summable.norm
  have n0₂ := q0₂.summable.norm
  have n1₁ := q1₁.summable.norm
  have n1₂ := q1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hR1 := q1₁.mul q0₂ s1
  have hR2 := (q0₁.mul q1₂ s2).mul_left β
  have hR := hR1.add hR2
  refine hR.congr_fun fun p => ?_
  have e : cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
        π * I * (p.1 : ℂ) ^ 2 * u₁ + π * I * (p.2 : ℂ) ^ 2 * u₂) =
      cexp (2 * π * I * p.1 * a₁ + π * I * (p.1 : ℂ) ^ 2 * u₁) *
        cexp (2 * π * I * p.2 * a₂ + π * I * (p.2 : ℂ) ^ 2 * u₂) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The direct side of the inversion formula. -/
lemma inversion_L (a₁ a₂ β : ℂ) {w₁ w₂ : ℂ} (h₁ : 0 < w₁.im) (h₂ : 0 < w₂.im) :
    HasSum (fun p : ℤ × ℤ => (((p.1 : ℂ) + a₁) + β * ((p.2 : ℂ) + a₂)) *
        cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w₁ + π * I * ((p.2 : ℂ) + a₂) ^ 2 * w₂))
      (cexp (π * I * a₁ ^ 2 * w₁) *
            (jacobiTheta₂' (a₁ * w₁) w₁ / (2 * π * I) + a₁ * jacobiTheta₂ (a₁ * w₁) w₁) *
          (cexp (π * I * a₂ ^ 2 * w₂) * jacobiTheta₂ (a₂ * w₂) w₂) +
        β * (cexp (π * I * a₁ ^ 2 * w₁) * jacobiTheta₂ (a₁ * w₁) w₁ *
          (cexp (π * I * a₂ ^ 2 * w₂) *
            (jacobiTheta₂' (a₂ * w₂) w₂ / (2 * π * I) + a₂ * jacobiTheta₂ (a₂ * w₂) w₂)))) := by
  have p0₁ := hasSum_P0 a₁ h₁
  have p0₂ := hasSum_P0 a₂ h₂
  have p1₁ := hasSum_P1 a₁ h₁
  have p1₂ := hasSum_P1 a₂ h₂
  have n0₁ := p0₁.summable.norm
  have n0₂ := p0₂.summable.norm
  have n1₁ := p1₁.summable.norm
  have n1₂ := p1₂.summable.norm
  have s1 := summable_mul_of_summable_norm n1₁ n0₂
  have s2 := summable_mul_of_summable_norm n0₁ n1₂
  have hL1 := p1₁.mul p0₂ s1
  have hL2 := (p0₁.mul p1₂ s2).mul_left β
  have hL := hL1.add hL2
  refine hL.congr_fun fun p => ?_
  rw [Complex.exp_add]
  ring

/-- The algebraic identity between the two sides. -/
lemma inversion_key (A₁ A₂ B₁ B₂ s₁ s₂ w : ℂ) (hs : s₁ * s₂ = r3 * (-I * w)) (hw0 : w ≠ 0) :
    (1 / s₁ * (1 / w) * B₁) * (1 / s₂ * A₂) +
        I * r3 * ((1 / s₁ * A₁) * (1 / s₂ * (1 / (3 * w)) * B₂)) =
      I / (r3 * w ^ 2) * (B₁ * A₂ + I / r3 * (A₁ * B₂)) := by
  have hr := r3_sq
  have hr0 := r3_ne_zero
  have e : 1 / s₁ * (1 / s₂) = I / (r3 * w) := by
    rw [one_div_mul_one_div, hs, div_eq_div_iff
      (mul_ne_zero hr0 (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0)) (mul_ne_zero hr0 hw0)]
    linear_combination r3 * w * Complex.I_sq
  have e2 : I * r3 / 3 = I / r3 := by
    rw [div_eq_div_iff (by norm_num) hr0]
    linear_combination I * hr
  calc (1 / s₁ * (1 / w) * B₁) * (1 / s₂ * A₂) +
        I * r3 * ((1 / s₁ * A₁) * (1 / s₂ * (1 / (3 * w)) * B₂))
      = (1 / s₁ * (1 / s₂)) * (1 / w) * (B₁ * A₂ + I * r3 / 3 * (A₁ * B₂)) := by
        field_simp
    _ = I / (r3 * w ^ 2) * (B₁ * A₂ + I / r3 * (A₁ * B₂)) := by
        rw [e, e2]
        field_simp

/-- The term of the dual series of the rectangular lattice `ℤ + ℤ √-3`. -/
noncomputable def uT (a₁ a₂ w : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + I / r3 * (p.2 : ℂ)) *
    cexp (2 * π * I * ((p.1 : ℂ) * a₁ + (p.2 : ℂ) * a₂) +
      π * I * (p.1 : ℂ) ^ 2 * (-1 / w) + π * I * (p.2 : ℂ) ^ 2 * (-1 / (3 * w)))

/-- The term of the direct series of the rectangular lattice `ℤ + ℤ √-3`. -/
noncomputable def lT (a₁ a₂ w : ℂ) (p : ℤ × ℤ) : ℂ :=
  (((p.1 : ℂ) + a₁) + I * r3 * ((p.2 : ℂ) + a₂)) *
    cexp (π * I * ((p.1 : ℂ) + a₁) ^ 2 * w + π * I * ((p.2 : ℂ) + a₂) ^ 2 * (3 * w))

/-- **Inversion formula with characteristic** for the rectangular lattice `ℤ + ℤ √-3`. -/
theorem inversion_char (a₁ a₂ : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ R : ℂ, HasSum (uT a₁ a₂ w) R ∧ HasSum (lT a₁ a₂ w) (I / (r3 * w ^ 2) * R) := by
  have hw3 := im_three_mul_pos hw
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  refine ⟨_, inversion_R a₁ a₂ (I / r3) (im_neg_one_div_pos hw) (im_neg_one_div_pos hw3), ?_⟩
  have h := inversion_L a₁ a₂ (I * r3) hw hw3
  rw [fe_P0 a₁ hw, fe_P0 a₂ hw3, fe_P1 a₁ hw, fe_P1 a₂ hw3] at h
  rw [inversion_key _ _ _ _ _ _ _ (sqrt_mul_sqrt3 hw) hw0] at h
  exact h

/-- Shifting the characteristic by a half period multiplies the dual terms by a sign. -/
lemma uT_half (a₁ a₂ w : ℂ) (p : ℤ × ℤ) :
    uT (a₁ - 1 / 2) (a₂ + 1 / 2) w p =
      uT a₁ a₂ w p * cexp (π * I * ((p.2 : ℂ) - (p.1 : ℂ))) := by
  unfold uT
  rw [mul_assoc ((p.1 : ℂ) + I / r3 * (p.2 : ℂ)), ← Complex.exp_add]
  congr 2
  ring

lemma cexp_pi_odd (t : ℤ) : cexp (π * I * (2 * (t : ℂ) + 1)) = -1 := by
  have e : (π : ℂ) * I * (2 * (t : ℂ) + 1) = (t : ℂ) * (2 * π * I) + π * I := by ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

lemma cexp_pi_even (t : ℤ) : cexp (π * I * (2 * (t : ℂ))) = 1 := by
  have e : (π : ℂ) * I * (2 * (t : ℂ)) = (t : ℂ) * (2 * π * I) := by ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

/-! ## Stage 2: theta series of the hexagonal lattice with periodic weights -/

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def ee (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- The additive character `j ↦ exp (2 π i j / M)` of the integers. -/
noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := cexp (2 * π * I * j / M)

/-- The cube root of unity `(-1 + √-3) / 2`. -/
noncomputable def om : ℂ := (-1 + I * r3) / 2

/-- The term of the theta series; the point `(x, y)` stands for `x + y ω`. -/
noncomputable def tt (σ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((p.1 : ℂ) + (p.2 : ℂ) * om) *
    ee (((p.1 : ℂ) ^ 2 - (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ) ^ 2) * σ)

/-- The theta series with weights `w`. -/
noncomputable def Th (w : ℤ → ℤ → ℂ) (σ : ℂ) : ℂ := ∑' p : ℤ × ℤ, w p.1 p.2 * tt σ p

/-- The finite Fourier transform of a weight on `(ℤ/M)²`. -/
noncomputable def FT (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

/-- Weights that are periodic of period `M` in each variable. -/
def Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  ring

lemma norm_ee (x : ℂ) : ‖ee x‖ = Real.exp (-2 * π * x.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  have e : 2 * (π : ℂ) * I * x = ((2 * π : ℝ) : ℂ) * (I * x) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  simp

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : eM M ((M : ℤ) * q) = 1 := by
  unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add, eM_mul_self hM, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma norm_eM (M : ℕ) (j : ℤ) : ‖eM M j‖ = 1 := by
  unfold eM
  have e : 2 * (π : ℂ) * I * (j : ℂ) / M = ((2 * π * j / M : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma eM_eq_ee (M : ℕ) (j : ℤ) : eM M j = ee ((j : ℂ) / M) := by
  unfold eM ee
  congr 1
  ring

/-- The norm of the term of the theta series. -/
lemma norm_tt (σ : ℂ) (p : ℤ × ℤ) :
    ‖tt σ p‖ = ‖(p.1 : ℂ) + (p.2 : ℂ) * om‖ *
      Real.exp (-2 * π * (((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) * σ.im)) := by
  unfold tt
  rw [norm_mul, norm_ee]
  congr 3
  have e : ((p.1 : ℂ) ^ 2 - (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ) ^ 2) * σ =
      (((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) * σ := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]

/-- The norm of the term decreases with the imaginary part. -/
lemma norm_tt_le {σ σ' : ℂ} (h : σ.im ≤ σ'.im) (p : ℤ × ℤ) : ‖tt σ' p‖ ≤ ‖tt σ p‖ := by
  rw [norm_tt, norm_tt]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((p.1 : ℝ) - (p.2 : ℝ)), sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : 0 < 2 * π := by positivity
  nlinarith

lemma class_const {M σ : ℂ} (hM : M ≠ 0) (hσ : σ ≠ 0) :
    M * (I / (r3 * (2 * M ^ 2 * σ) ^ 2)) = -(1 / (3 * M ^ 3 * σ ^ 2)) * (r3 / (4 * I)) := by
  have hr := r3_sq
  have hr0 := r3_ne_zero
  have hI := I_ne_zero
  field_simp
  linear_combination 4 * hr + 12 * Complex.I_sq

/-- The direct side of one coset of the rectangular sublattice in a class of `ℤ[ω]`. -/
lemma coset_direct {M : ℕ} (hM : 0 < M) (g₁ g₂ ε : ℤ) (hε : ε = 0 ∨ ε = 1) (σ a₁ a₂ S : ℂ)
    (h₁ : a₁ = (2 * g₁ - g₂ : ℂ) / (2 * M) - ε / 2) (h₂ : a₂ = (g₂ : ℂ) / (2 * M) + ε / 2)
    (hS : HasSum (lT a₁ a₂ (2 * (M : ℂ) ^ 2 * σ)) S) :
    HasSum (fun n : ℤ × ℤ => if n.2 % 2 = ε then tt σ (g₁ + M * n.1, g₂ + M * n.2) else 0)
      ((M : ℂ) * S) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hinj : Function.Injective (fun p : ℤ × ℤ => ((p.1 + p.2, 2 * p.2 + ε) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    have h2 : a.2 = b.2 := by linarith [hab.2]
    exact Prod.ext (by linarith [hab.1]) h2
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro n hn
    rw [if_neg]
    intro h
    apply hn
    have h3 : 2 * ((n.2 - ε) / 2) = n.2 - ε := by omega
    exact ⟨(n.1 - (n.2 - ε) / 2, (n.2 - ε) / 2),
      Prod.ext (by simp only; ring) (by simp only; linarith)⟩
  · refine (hS.mul_left (M : ℂ)).congr_fun fun p => ?_
    have hpar : (2 * p.2 + ε) % 2 = ε := by
      rcases hε with rfl | rfl <;> omega
    have e1 : (M : ℂ) * (((p.1 : ℂ) + a₁) + I * r3 * ((p.2 : ℂ) + a₂)) =
        ((g₁ + M * (p.1 + p.2) : ℤ) : ℂ) + ((g₂ + M * (2 * p.2 + ε) : ℤ) : ℂ) * om := by
      rw [h₁, h₂]
      unfold om
      push_cast
      field_simp
      ring
    have e2 : (π : ℂ) * I * ((p.1 : ℂ) + a₁) ^ 2 * (2 * (M : ℂ) ^ 2 * σ) +
        π * I * ((p.2 : ℂ) + a₂) ^ 2 * (3 * (2 * (M : ℂ) ^ 2 * σ)) =
        2 * π * I * ((((g₁ + M * (p.1 + p.2) : ℤ) : ℂ) ^ 2 -
          ((g₁ + M * (p.1 + p.2) : ℤ) : ℂ) * ((g₂ + M * (2 * p.2 + ε) : ℤ) : ℂ) +
          ((g₂ + M * (2 * p.2 + ε) : ℤ) : ℂ) ^ 2) * σ) := by
      rw [h₁, h₂]
      push_cast
      field_simp
      ring
    show (if (2 * p.2 + ε) % 2 = ε then
        tt σ (g₁ + M * (p.1 + p.2), g₂ + M * (2 * p.2 + ε)) else 0) = _
    rw [if_pos hpar]
    unfold tt ee lT
    simp only
    rw [← e1, ← e2]
    exact mul_assoc _ _ _

/-- The dual terms at the points of `ℤ[ω]`. -/
lemma uT_eq {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : σ ≠ 0) (v : ℤ × ℤ) :
    uT ((2 * g₁ - g₂ : ℂ) / (2 * M)) ((g₂ : ℂ) / (2 * M)) (2 * (M : ℂ) ^ 2 * σ)
        (-v.2, 2 * v.1 - v.2) =
      2 * I / r3 * (eM M (v.1 * g₂ - v.2 * g₁) * tt (-1 / (3 * (M : ℂ) ^ 2 * σ)) v) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hr0 := r3_ne_zero
  have e3 : cexp (2 * π * I * (((-v.2 : ℤ) : ℂ) * ((2 * g₁ - g₂ : ℂ) / (2 * M)) +
          ((2 * v.1 - v.2 : ℤ) : ℂ) * ((g₂ : ℂ) / (2 * M))) +
        π * I * ((-v.2 : ℤ) : ℂ) ^ 2 * (-1 / (2 * (M : ℂ) ^ 2 * σ)) +
        π * I * ((2 * v.1 - v.2 : ℤ) : ℂ) ^ 2 * (-1 / (3 * (2 * (M : ℂ) ^ 2 * σ)))) =
      eM M (v.1 * g₂ - v.2 * g₁) *
        ee (((v.1 : ℂ) ^ 2 - (v.1 : ℂ) * (v.2 : ℂ) + (v.2 : ℂ) ^ 2) *
          (-1 / (3 * (M : ℂ) ^ 2 * σ))) := by
    unfold eM ee
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have e4 : ((-v.2 : ℤ) : ℂ) + I / r3 * ((2 * v.1 - v.2 : ℤ) : ℂ) =
      2 * I / r3 * ((v.1 : ℂ) + (v.2 : ℂ) * om) := by
    unfold om
    push_cast
    field_simp
    linear_combination (-(v.2 : ℂ) * r3) * Complex.I_sq
  unfold uT tt
  simp only
  rw [e3, e4]
  ring

/-- One residue class: the sum over `g + M ℤ[ω]` and its dual sum. -/
lemma class_inversion {M : ℕ} (hM : 0 < M) (g₁ g₂ : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    ∃ R : ℂ,
      HasSum (fun v : ℤ × ℤ => eM M (v.1 * g₂ - v.2 * g₁) *
        tt (-1 / (3 * (M : ℂ) ^ 2 * σ)) v) R ∧
      HasSum (fun n : ℤ × ℤ => tt σ (g₁ + M * n.1, g₂ + M * n.2))
        (-(1 / (3 * (M : ℂ) ^ 3 * σ ^ 2)) * R) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσ
  have hr0 := r3_ne_zero
  have hw : 0 < (2 * (M : ℂ) ^ 2 * σ).im := by
    have e : 2 * (M : ℂ) ^ 2 * σ = ((2 * (M : ℝ) ^ 2 : ℝ) : ℂ) * σ := by push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  -- the two cosets of the rectangular sublattice
  obtain ⟨R0, hR0, hL0⟩ := inversion_char ((2 * g₁ - g₂ : ℂ) / (2 * M)) ((g₂ : ℂ) / (2 * M)) hw
  obtain ⟨R1, hR1, hL1⟩ :=
    inversion_char ((2 * g₁ - g₂ : ℂ) / (2 * M) - 1 / 2) ((g₂ : ℂ) / (2 * M) + 1 / 2) hw
  -- the dual side: only the points with coordinates of the same parity remain
  have hinj : Function.Injective (fun v : ℤ × ℤ => ((-v.2, 2 * v.1 - v.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    have h2 : a.2 = b.2 := by linarith [hab.1]
    exact Prod.ext (by linarith [hab.2]) h2
  have hj := (Function.Injective.hasSum_iff hinj (f := fun p : ℤ × ℤ =>
      uT ((2 * g₁ - g₂ : ℂ) / (2 * M)) ((g₂ : ℂ) / (2 * M)) (2 * (M : ℂ) ^ 2 * σ) p +
      uT ((2 * g₁ - g₂ : ℂ) / (2 * M) - 1 / 2) ((g₂ : ℂ) / (2 * M) + 1 / 2)
        (2 * (M : ℂ) ^ 2 * σ) p) ?_).mpr (hR0.add hR1)
  swap
  · intro p hp
    obtain ⟨t, ht⟩ : ∃ t : ℤ, p.2 - p.1 = 2 * t + 1 := by
      refine ⟨(p.2 - p.1) / 2, ?_⟩
      by_contra hne
      have h0 : 2 * ((p.2 - p.1) / 2) = p.2 - p.1 := by omega
      exact hp ⟨((p.2 - p.1) / 2, -p.1), Prod.ext (by simp) (by simp only; linarith)⟩
    have htC : (p.2 : ℂ) - (p.1 : ℂ) = 2 * (t : ℂ) + 1 := by
      have h1 := congrArg (Int.cast : ℤ → ℂ) ht
      push_cast at h1
      exact h1
    rw [uT_half, htC, cexp_pi_odd]
    ring
  refine ⟨r3 / (4 * I) * (R0 + R1), (hj.mul_left (r3 / (4 * I))).congr_fun fun v => ?_, ?_⟩
  · have e : cexp (π * I * ((((2 * v.1 - v.2 : ℤ) : ℂ)) - ((-v.2 : ℤ) : ℂ))) = 1 := by
      have e' : (π : ℂ) * I * ((((2 * v.1 - v.2 : ℤ) : ℂ)) - ((-v.2 : ℤ) : ℂ)) =
          π * I * (2 * (v.1 : ℂ)) := by
        push_cast
        ring
      rw [e', cexp_pi_even]
    show _ = r3 / (4 * I) * (_ + _)
    rw [uT_half, e, uT_eq hM g₁ g₂ hσ0 v]
    have hI := I_ne_zero
    field_simp
    ring
  · have h0 := coset_direct hM g₁ g₂ 0 (Or.inl rfl) σ _ _ _ (by push_cast; ring)
      (by push_cast; ring) hL0
    have h1 := coset_direct hM g₁ g₂ 1 (Or.inr rfl) σ _ _ _ (by push_cast; ring)
      (by push_cast; ring) hL1
    have e : -(1 / (3 * (M : ℂ) ^ 3 * σ ^ 2)) * (r3 / (4 * I) * (R0 + R1)) =
        (M : ℂ) * (I / (r3 * (2 * (M : ℂ) ^ 2 * σ) ^ 2) * R0) +
          (M : ℂ) * (I / (r3 * (2 * (M : ℂ) ^ 2 * σ) ^ 2) * R1) := by
      rw [← mul_assoc, ← class_const hM' hσ0]
      ring
    rw [e]
    refine (h0.add h1).congr_fun fun n => ?_
    rcases Int.emod_two_eq_zero_or_one n.2 with h | h
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos h, zero_add]

/-- The terms of the theta series are summable. -/
lemma summable_tt {σ : ℂ} (hσ : 0 < σ.im) : Summable (tt σ) := by
  obtain ⟨R, -, hL⟩ := class_inversion (M := 1) one_pos 0 0 hσ
  refine hL.summable.congr fun n => ?_
  simp

/-- A periodic weight is bounded. -/
lemma Per.bounded {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) :
    ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun x y => ?_⟩
  have e : w x y = w (x % M) (y % M) := by
    have h1 := (hw (x % M) y (x / M)).1
    have h2 := (hw (x % M) (y % M) (y / M)).2
    rw [Int.emod_add_mul_ediv] at h1 h2
    exact h1.trans h2
  rw [e]
  have hx : x % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : y % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  calc ‖w (x % M) (y % M)‖ ≤ ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w (x % M) s‖ :=
        Finset.single_le_sum (f := fun s => ‖w (x % M) s‖) (fun _ _ => norm_nonneg _) hy
    _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖ :=
        Finset.single_le_sum (f := fun r => ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hx

/-- The Fourier transform of a weight is bounded. -/
lemma FT_bounded (M : ℕ) (w : ℤ → ℤ → ℂ) : ∃ C : ℝ, ∀ k l : ℤ, ‖FT M w k l‖ ≤ C := by
  refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, ‖w r s‖, fun k l => ?_⟩
  unfold FT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_eM, mul_one]

/-- The theta series of a bounded weight converges. -/
lemma summable_Th {w : ℤ → ℤ → ℂ} (hw : ∃ C : ℝ, ∀ x y : ℤ, ‖w x y‖ ≤ C) {σ : ℂ}
    (hσ : 0 < σ.im) : Summable (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p) := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm_bounded ((summable_tt hσ).norm.mul_left C) fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

/-- The term of the theta series restricted to a residue class. -/
noncomputable def mask (M : ℕ) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if (M : ℤ) ∣ p.1 - g.1 ∧ (M : ℤ) ∣ p.2 - g.2 then F p else 0

lemma hasSum_mask {M : ℕ} (hM : 0 < M) (g : ℤ × ℤ) (F : ℤ × ℤ → ℂ) {S : ℂ}
    (h : HasSum (fun n : ℤ × ℤ => F (g.1 + M * n.1, g.2 + M * n.2)) S) :
    HasSum (mask M g F) S := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinj : Function.Injective (fun n : ℤ × ℤ => ((g.1 + M * n.1, g.2 + M * n.2) : ℤ × ℤ)) := by
    intro a b hab
    simp only [Prod.mk.injEq, add_right_inj] at hab
    exact Prod.ext (mul_left_cancel₀ hM' hab.1) (mul_left_cancel₀ hM' hab.2)
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro p hp
    unfold mask
    rw [if_neg]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hp ⟨(a, b), Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  · refine h.congr_fun fun n => ?_
    simp [mask]

lemma sum_mask {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) (F : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    ∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * mask M g F p =
      w p.1 p.2 * F p := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hx : p.1 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  have hy : p.2 % M ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
  rw [Finset.sum_eq_single (p.1 % M, p.2 % M)]
  · have e : w (p.1 % M) (p.2 % M) = w p.1 p.2 := by
      have h1 := (hw (p.1 % M) p.2 (p.1 / M)).1
      have h2 := (hw (p.1 % M) (p.2 % M) (p.2 / M)).2
      rw [Int.emod_add_mul_ediv] at h1 h2
      exact (h1.trans h2).symm
    unfold mask
    rw [if_pos ⟨Int.dvd_self_sub_of_emod_eq rfl, Int.dvd_self_sub_of_emod_eq rfl⟩, e]
  · intro g hg hne
    unfold mask
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hg
    apply hne
    have e1 : p.1 % M = g.1 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1),
        Int.emod_eq_of_lt hg.1.1 hg.1.2]
    have e2 : p.2 % M = g.2 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2),
        Int.emod_eq_of_lt hg.2.1 hg.2.2]
    exact Prod.ext e1.symm e2.symm
  · intro h
    exact absurd (Finset.mem_product.mpr ⟨hx, hy⟩) h

/-- **The inversion formula** of the theta series of a periodic weight. -/
theorem Th_inversion {M : ℕ} (hM : 0 < M) {w : ℤ → ℤ → ℂ} (hw : Per M w) {σ : ℂ}
    (hσ : 0 < σ.im) :
    Th w σ = -(1 / (3 * (M : ℂ) ^ 3 * σ ^ 2)) *
      Th (fun x y => FT M w (-y) x) (-1 / (3 * (M : ℂ) ^ 2 * σ)) := by
  classical
  choose R hR hL using fun g : ℤ × ℤ => class_inversion hM g.1 g.2 hσ
  have h1 : HasSum (fun p : ℤ × ℤ => w p.1 p.2 * tt σ p)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M,
        w g.1 g.2 * (-(1 / (3 * (M : ℂ) ^ 3 * σ ^ 2)) * R g)) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (p : ℤ × ℤ) => w g.1 g.2 * mask M g (tt σ) p)
      (a := fun g => w g.1 g.2 * (-(1 / (3 * (M : ℂ) ^ 3 * σ ^ 2)) * R g))
      (fun g _ => (hasSum_mask hM g (tt σ) (hL g)).mul_left (w g.1 g.2))
    refine h.congr_fun fun p => ?_
    exact (sum_mask hM hw (tt σ) p).symm
  have h2 : HasSum (fun k : ℤ × ℤ => FT M w (-k.2) k.1 * tt (-1 / (3 * (M : ℂ) ^ 2 * σ)) k)
      (∑ g ∈ Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M, w g.1 g.2 * R g) := by
    have h := hasSum_sum (s := Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M)
      (f := fun (g : ℤ × ℤ) (k : ℤ × ℤ) =>
        w g.1 g.2 * (eM M (k.1 * g.2 - k.2 * g.1) * tt (-1 / (3 * (M : ℂ) ^ 2 * σ)) k))
      (a := fun g => w g.1 g.2 * R g)
      (fun g _ => (hR g).mul_left (w g.1 g.2))
    refine h.congr_fun fun k => ?_
    unfold FT
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : r * -k.2 + s * k.1 = k.1 * s - k.2 * r := by ring
    rw [e]
    ring
  unfold Th
  rw [h1.tsum_eq, h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-! ## Stage 3: finite Fourier analysis on `(ℤ/M)²` -/

/-- The Chinese remainder theorem for sums: for coprime `m` and `n`, a sum over the residues modulo
`m * n` of a function of period `m * n` is the double sum over `a` modulo `m` and `c` modulo `n` of
its values at `n * a + m * c`. -/
lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

/-- The Fourier transform modulo `m * n` of a product of a weight of period `m` and a weight of
period `n`, for coprime `m` and `n`, is a product of Fourier transforms modulo `m` and modulo
`n`. -/
lemma FT_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per m f) (hg : Per n g) (k l : ℤ) :
    FT (m * n) (fun a b ↦ f a b * g a b) k l =
      FT m (fun a b ↦ f (n * a) (n * b)) k l *
        FT n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold FT
  rw [hcast]
  -- the Chinese remainder theorem in the first variable
  rw [crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * eM (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, eM_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  -- the Chinese remainder theorem in the second variable
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        eM (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) *
          (g (m * c) (m * c') * eM n (c * k + c' * l)) := by
    intro a c
    rw [crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      eM (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, eM_add, eM_scale_right hm hn, eM_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, eM_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  -- the sum of products is the product of the sums
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

/-- A sum over the residues `0 ≤ r < N` of a function of `r` modulo `N` is a sum over `ZMod N`. -/
lemma sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

/-- A periodic function of the integers as a function on `ZMod d`. -/
lemma periodic_eq_zmod {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (r : ℤ) : haveI : NeZero d := ⟨hd.ne'⟩
    F r = F (((r : ZMod d).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_intCast]
  have h := hF (r % d) (r / d)
  rw [Int.emod_add_mul_ediv] at h
  exact h

/-- A sum of a periodic function over a full system of residues is invariant under shifts. -/
lemma sum_Ico_shift {d : ℕ} (hd : 0 < d) (F : ℤ → ℂ) (hF : ∀ x q : ℤ, F (x + d * q) = F x)
    (s : ℤ) : ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s) = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r := by
  have : NeZero d := ⟨hd.ne'⟩
  calc ∑ r ∈ Finset.Ico (0 : ℤ) d, F (r + s)
      = ∑ r ∈ Finset.Ico (0 : ℤ) d,
          (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ)) (r : ZMod d) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [periodic_eq_zmod hd F hF (r + s)]
        push_cast
        rfl
    _ = ∑ x : ZMod d, F (((x + (s : ZMod d)).val : ℕ) : ℤ) :=
        sum_Ico_zmod d (fun x : ZMod d => F (((x + (s : ZMod d)).val : ℕ) : ℤ))
    _ = ∑ x : ZMod d, F ((x.val : ℕ) : ℤ) :=
        Equiv.sum_comp (Equiv.addRight (s : ZMod d)) (fun x : ZMod d => F ((x.val : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, (fun x : ZMod d => F ((x.val : ℕ) : ℤ)) (r : ZMod d) :=
        (sum_Ico_zmod d (fun x : ZMod d => F ((x.val : ℕ) : ℤ))).symm
    _ = ∑ r ∈ Finset.Ico (0 : ℤ) d, F r :=
        Finset.sum_congr rfl fun r _ => (periodic_eq_zmod hd F hF r).symm

/-- The quadratic Gauss sum modulo `d` with multiplier `k`. -/
noncomputable def GS (d : ℕ) (k : ℤ) : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2)

/-- Completing the square in a quadratic Gauss sum with a linear term. -/
lemma quad_shift {d : ℕ} (hd : 0 < d) (k c u : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, eM d (k * r ^ 2 + r * u) = eM d (c * u ^ 2) * GS d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r : ℤ, eM d (k * r ^ 2 + r * u) =
      eM d (c * u ^ 2) * eM d (k * (r + (-(2 * c * u))) ^ 2) := by
    intro r
    have e : k * r ^ 2 + r * u =
        (c * u ^ 2 + k * (r + (-(2 * c * u))) ^ 2) + (d : ℤ) * (t * (r * u - c * u ^ 2)) := by
      linear_combination (r * u - c * u ^ 2) * ht
    rw [e, eM_add_mul hd, eM_add]
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  congr 1
  refine sum_Ico_shift hd (fun r => eM d (k * r ^ 2)) (fun x q => ?_) _
  have e : k * (x + (d : ℤ) * q) ^ 2 = k * x ^ 2 + (d : ℤ) * (k * (2 * x * q + d * q ^ 2)) := by
    ring
  show eM d (k * (x + (d : ℤ) * q) ^ 2) = eM d (k * x ^ 2)
  rw [e, eM_add_mul hd]

/-- A double sum of a periodic function over a full system of residues is invariant under
shifts. -/
lemma sum_Ico_shift2 {d : ℕ} (hd : 0 < d) (F : ℤ → ℤ → ℂ) (hF : Per d F) (a b : ℤ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) d, ∑ s ∈ Finset.Ico (0 : ℤ) d, F (r + a) (s + b) =
      ∑ r ∈ Finset.Ico (0 : ℤ) d, ∑ s ∈ Finset.Ico (0 : ℤ) d, F r s := by
  have e1 : ∀ r : ℤ, ∑ s ∈ Finset.Ico (0 : ℤ) d, F (r + a) (s + b) =
      ∑ s ∈ Finset.Ico (0 : ℤ) d, F (r + a) s :=
    fun r => sum_Ico_shift hd (fun s => F (r + a) s) (fun x q => (hF _ x q).2) b
  rw [Finset.sum_congr rfl fun r _ => e1 r]
  exact sum_Ico_shift hd (fun r => ∑ s ∈ Finset.Ico (0 : ℤ) d, F r s)
    (fun x q => Finset.sum_congr rfl fun s _ => (hF x s q).1) a

/-- The Gauss sum of the hexagonal lattice modulo `d` with multiplier `k`. -/
noncomputable def QE (d : ℕ) (k : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) d, ∑ s ∈ Finset.Ico (0 : ℤ) d, eM d (k * (r ^ 2 - r * s + s ^ 2))

/-- A quadratic exponential weight of modulus `d` has period `d`. -/
lemma per_gauss {d : ℕ} (hd : 0 < d) (k : ℤ) :
    Per d (fun x y => eM d (k * (x ^ 2 - x * y + y ^ 2))) := by
  intro x y q
  constructor
  · have e : k * ((x + (d : ℤ) * q) ^ 2 - (x + (d : ℤ) * q) * y + y ^ 2) =
        k * (x ^ 2 - x * y + y ^ 2) + (d : ℤ) * (k * q * (2 * x + d * q - y)) := by ring
    show eM d (k * ((x + (d : ℤ) * q) ^ 2 - (x + (d : ℤ) * q) * y + y ^ 2)) =
      eM d (k * (x ^ 2 - x * y + y ^ 2))
    rw [e, eM_add_mul hd]
  · have e : k * (x ^ 2 - x * (y + (d : ℤ) * q) + (y + (d : ℤ) * q) ^ 2) =
        k * (x ^ 2 - x * y + y ^ 2) + (d : ℤ) * (k * q * (2 * y + d * q - x)) := by ring
    show eM d (k * (x ^ 2 - x * (y + (d : ℤ) * q) + (y + (d : ℤ) * q) ^ 2)) =
      eM d (k * (x ^ 2 - x * y + y ^ 2))
    rw [e, eM_add_mul hd]

/-- Completing the square: the Fourier transform of a quadratic exponential weight. -/
lemma FT_gauss {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 3 * k * c + 1) (u v : ℤ) :
    FT d (fun x y => eM d (k * (x ^ 2 - x * y + y ^ 2))) u v =
      eM d (c * (u ^ 2 + u * v + v ^ 2)) * QE d k := by
  obtain ⟨t, ht⟩ := h
  have hterm : ∀ r s : ℤ, eM d (k * (r ^ 2 - r * s + s ^ 2)) * eM d (r * u + s * v) =
      eM d (c * (u ^ 2 + u * v + v ^ 2)) *
        eM d (k * ((r + -(c * (2 * u + v))) ^ 2 -
          (r + -(c * (2 * u + v))) * (s + -(c * (u + 2 * v))) +
          (s + -(c * (u + 2 * v))) ^ 2)) := by
    intro r s
    have e : k * (r ^ 2 - r * s + s ^ 2) + (r * u + s * v) =
        (c * (u ^ 2 + u * v + v ^ 2) + k * ((r + -(c * (2 * u + v))) ^ 2 -
          (r + -(c * (2 * u + v))) * (s + -(c * (u + 2 * v))) +
          (s + -(c * (u + 2 * v))) ^ 2)) +
          (d : ℤ) * (t * (r * u + s * v - c * (u ^ 2 + u * v + v ^ 2))) := by
      linear_combination (r * u + s * v - c * (u ^ 2 + u * v + v ^ 2)) * ht
    rw [← eM_add, e, eM_add_mul hd, eM_add]
  have hshift : ∑ r ∈ Finset.Ico (0 : ℤ) d, ∑ s ∈ Finset.Ico (0 : ℤ) d,
      eM d (k * ((r + -(c * (2 * u + v))) ^ 2 -
          (r + -(c * (2 * u + v))) * (s + -(c * (u + 2 * v))) +
          (s + -(c * (u + 2 * v))) ^ 2)) = QE d k :=
    sum_Ico_shift2 hd (fun x y : ℤ => eM d (k * (x ^ 2 - x * y + y ^ 2))) (per_gauss hd k) _ _
  unfold FT
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hterm r s, ← hshift,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]

/-- The Gauss sum of the hexagonal lattice as a product of two quadratic Gauss sums. -/
lemma QE_eq_GS {d : ℕ} (hd : 0 < d) (k c : ℤ) (h : (d : ℤ) ∣ 4 * k * c + 1) :
    QE d k = GS d (k + c * k ^ 2) * GS d k := by
  have hin : ∀ r : ℤ, ∑ s ∈ Finset.Ico (0 : ℤ) d, eM d (k * (r ^ 2 - r * s + s ^ 2)) =
      eM d ((k + c * k ^ 2) * r ^ 2) * GS d k := by
    intro r
    have hterm : ∀ s : ℤ, eM d (k * (r ^ 2 - r * s + s ^ 2)) =
        eM d (k * r ^ 2) * eM d (k * s ^ 2 + s * (-(k * r))) := by
      intro s
      rw [← eM_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum,
      quad_shift hd k c (-(k * r)) h, ← mul_assoc, ← eM_add]
    congr 2
    ring
  unfold QE
  rw [Finset.sum_congr rfl fun r _ => hin r, ← Finset.sum_mul]
  rfl

/-- The Fourier transform of the weight twisted by a quadratic exponential of coprime
modulus. -/
lemma FT_twist {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcop : Nat.Coprime m d) {φ : ℤ → ℤ → ℂ}
    (hφ : Per m φ) (ε : ℂ) (hε : ∀ x y : ℤ, φ (d * x) (d * y) = ε * φ x y) (hε2 : ε * ε = 1)
    (b c : ℤ) (h : (d : ℤ) ∣ 3 * (b * (m : ℤ) ^ 2) * c + 1)
    (hG : QE d (b * (m : ℤ) ^ 2) = ε * d) (u v : ℤ) :
    FT (m * d) (fun x y => φ x y * eM d (b * (x ^ 2 - x * y + y ^ 2))) u v *
        eM d (-(c * (u ^ 2 + u * v + v ^ 2))) = d * FT m φ u v := by
  rw [FT_mul hm hd hcop hφ (per_gauss hd b)]
  have e1 : FT m (fun a b => φ (d * a) (d * b)) u v = ε * FT m φ u v := by
    unfold FT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show φ (d * r) (d * s) * eM m (r * u + s * v) = ε * (φ r s * eM m (r * u + s * v))
    rw [hε]
    ring
  have e2 : (fun a b' : ℤ => eM d (b * (((m : ℤ) * a) ^ 2 - (m : ℤ) * a * ((m : ℤ) * b') +
      ((m : ℤ) * b') ^ 2))) = fun x y => eM d (b * (m : ℤ) ^ 2 * (x ^ 2 - x * y + y ^ 2)) := by
    funext x y
    congr 1
    ring
  rw [e1, e2, FT_gauss hd _ c h, hG]
  have e3 : eM d (c * (u ^ 2 + u * v + v ^ 2)) * eM d (-(c * (u ^ 2 + u * v + v ^ 2))) = 1 := by
    rw [← eM_add, add_neg_cancel]
    simp [eM]
  linear_combination (d : ℂ) * FT m φ u v * ε * ε * e3 + (d : ℂ) * FT m φ u v * hε2

/-! ## Stage 4: the Gauss sum of the hexagonal lattice modulo a prime -/

/-- The quadratic character modulo `3`: the sign `(d | 3)` of a `d` prime to `3`. -/
noncomputable def chi3 (d : ℤ) : ℂ := if d % 3 = 1 then 1 else -1

lemma chi3_mul_self (d : ℤ) : chi3 d * chi3 d = 1 := by
  unfold chi3
  split_ifs <;> norm_num

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with complex values. -/
noncomputable def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiP_quad : (chiP p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma chiP_ne_one (hp2 : p ≠ 2) : chiP p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

lemma chiP_zero : chiP p 0 = 0 := MulChar.map_zero _

lemma chiP_sq {x : ZMod p} (hx : x ≠ 0) : chiP p x * chiP p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold chiP
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

/-- The Gauss sum of the quadratic character. -/
noncomputable def GP (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiP p) ZMod.stdAddChar

lemma GP_sq (hp2 : p ≠ 2) : GP p ^ 2 = chiP p (-1) * p := by
  have h := gaussSum_sq (chiP_ne_one hp2) chiP_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

/-- The expansion of the quadratic character in additive characters. -/
lemma chiP_mul_GP (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) = chiP p x * GP p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, chiP_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiP_ne_one hp2)
  · have h := gaussSum_mulShift (chiP p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiP p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiP p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, GP, ← h, ← mul_assoc, chiP_sq hx, one_mul]

/-- The quadratic Gauss sum `∑ ψ (t a²)`. -/
lemma sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiP p t * GP p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        chiP p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (ringChar_ne_two hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        chiP p x + 1 := by
      unfold chiP
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, chiP_mul_GP hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

/-- The Gauss sum modulo an odd prime in terms of the quadratic character. -/
lemma GS_prime_eq (hp2 : p ≠ 2) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    GS p k = chiP p (k : ZMod p) * GP p := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← sum_sq hp2 hk0,
    ← sum_Ico_zmod p (fun a : ZMod p => (ZMod.stdAddChar ((k : ZMod p) * a ^ 2) : ℂ))]
  unfold GS
  refine Finset.sum_congr rfl fun r _ => ?_
  show eM p (k * r ^ 2) = ZMod.stdAddChar ((k : ZMod p) * (r : ZMod p) ^ 2)
  rw [← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rfl

/-- The quadratic character of `-3` modulo a prime `p > 3` is the quadratic character of `p`
modulo `3` (quadratic reciprocity). -/
lemma chiP_neg_three (hp2 : p ≠ 2) (hp3 : p ≠ 3) : chiP p (-3) = chi3 (p : ℤ) := by
  have hF := ringChar_ne_two hp2
  have hF3 : ringChar (ZMod p) ≠ 3 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp3
  have h3 := quadraticChar_odd_prime hF (p := 3) (by norm_num) hF3
  have hm1 := quadraticChar_neg_one hF
  rw [ZMod.card] at h3 hm1
  have e : (-3 : ZMod p) = -1 * ((3 : ℕ) : ZMod p) := by
    push_cast
    ring
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hp3' : p % 3 = 1 ∨ p % 3 = 2 := by
    have h' : ¬ 3 ∣ p := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp h).symm
    omega
  have hc : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  have hval : quadraticChar (ZMod p) (-3) = if (p : ℤ) % 3 = 1 then 1 else -1 := by
    rw [e, map_mul, hm1, h3]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4, hc]
      rcases hp3' with h | h
      · rw [h, if_pos (by omega)]
        decide
      · rw [h, if_neg (by omega)]
        decide
    · rw [ZMod.χ₄_nat_three_mod_four h4, hc]
      rcases hp3' with h | h
      · rw [h, if_pos (by omega)]
        decide
      · rw [h, if_neg (by omega)]
        decide
  unfold chiP chi3
  rw [MulChar.ringHomComp_apply, hval]
  split_ifs <;> simp

/-- The product of the two Gauss sums modulo a prime `p > 3` with multipliers `k` and `k'`,
`4 k' ≡ 3 k (mod p)`. -/
lemma GS_prod_prime (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k k' : ℤ) (hk : ¬ (p : ℤ) ∣ k)
    (h : (p : ℤ) ∣ 4 * k' - 3 * k) : GS p k * GS p k' = chi3 (p : ℤ) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk' : ¬ (p : ℤ) ∣ k' := by
    intro h'
    have h3k : (p : ℤ) ∣ 3 * k := by
      have e : 3 * k = 4 * k' - (4 * k' - 3 * k) := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left h' _) h
    rcases hpp.dvd_or_dvd h3k with h1 | h1
    · have h2 : p ∣ 3 := by exact_mod_cast h1
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h2)
    · exact hk h1
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 := two_ne_zero_zmod hp2
  have hz : (4 : ZMod p) * (k' : ZMod p) = 3 * (k : ZMod p) := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * k' - 3 * k) p).mpr h
    push_cast at h1
    linear_combination h1
  have hc : chiP p (k' : ZMod p) = chiP p 3 * chiP p (k : ZMod p) := by
    have h4 : chiP p (4 : ZMod p) = 1 := by
      have e : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [e, map_mul, chiP_sq h2]
    have h1 := congrArg (chiP p) hz
    rw [map_mul, map_mul, h4, one_mul] at h1
    exact h1
  rw [GS_prime_eq hp2 k hk, GS_prime_eq hp2 k' hk', hc]
  have e : chiP p (-3) = chiP p (-1) * chiP p 3 := by
    rw [← map_mul]
    congr 1
    ring
  have h3 := chiP_neg_three hp2 hp3
  rw [e] at h3
  have hsq := chiP_sq hk0
  have hG := GP_sq hp2
  linear_combination (chiP p 3 * GP p ^ 2) * hsq + chiP p 3 * hG + (p : ℂ) * h3

/-- **The Gauss sum of the hexagonal lattice** modulo a prime `p > 3` is `(p | 3) p`. -/
theorem QE_prime (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    QE p k = chi3 (p : ℤ) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h4k : ¬ (p : ℤ) ∣ 4 * k := by
    intro h
    rcases hpp.dvd_or_dvd h with h1 | h1
    · have h2 : p ∣ 2 * 2 := by exact_mod_cast h1
      rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3 <;>
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
    · exact hk h1
  obtain ⟨u, v, huv⟩ := (Prime.coprime_iff_not_dvd hpp).mpr h4k
  have hdvd : (p : ℤ) ∣ 4 * k * (-v) + 1 := ⟨u, by linear_combination -huv⟩
  rw [QE_eq_GS hp.pos k (-v) hdvd, mul_comm]
  exact GS_prod_prime hp2 hp3 k (k + -v * k ^ 2) hk ⟨k * u, by linear_combination -k * huv⟩

end Prime

/-! ## Stage 5: transformation of the theta series under the modular group -/

/-- A weight of period `m` has period `m * n`. -/
lemma Per.mul_right {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) (n : ℕ) : Per (m * n) w := by
  intro a b q
  have e : ((m * n : ℕ) : ℤ) * q = (m : ℤ) * (n * q) := by push_cast; ring
  rw [e]
  exact hw a b (n * q)

/-- The weight twisted by a quadratic exponential of modulus `n` has period `m * n`. -/
lemma Per.twist {m : ℕ} {w : ℤ → ℤ → ℂ} (hw : Per m w) {n : ℕ} (hn : 0 < n) (b : ℤ) :
    Per (m * n) (fun x y => w x y * eM n (b * (x ^ 2 - x * y + y ^ 2))) := by
  intro x y q
  have h := hw.mul_right n x y q
  constructor
  · have e : b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 - (x + ((m * n : ℕ) : ℤ) * q) * y + y ^ 2) =
        b * (x ^ 2 - x * y + y ^ 2) + (n : ℤ) * (b * m * q * (2 * x + m * n * q - y)) := by
      push_cast
      ring
    show w (x + ((m * n : ℕ) : ℤ) * q) y *
        eM n (b * ((x + ((m * n : ℕ) : ℤ) * q) ^ 2 - (x + ((m * n : ℕ) : ℤ) * q) * y + y ^ 2)) =
      w x y * eM n (b * (x ^ 2 - x * y + y ^ 2))
    rw [h.1, e, eM_add_mul hn]
  · have e : b * (x ^ 2 - x * (y + ((m * n : ℕ) : ℤ) * q) + (y + ((m * n : ℕ) : ℤ) * q) ^ 2) =
        b * (x ^ 2 - x * y + y ^ 2) + (n : ℤ) * (b * m * q * (2 * y + m * n * q - x)) := by
      push_cast
      ring
    show w x (y + ((m * n : ℕ) : ℤ) * q) *
        eM n (b * (x ^ 2 - x * (y + ((m * n : ℕ) : ℤ) * q) + (y + ((m * n : ℕ) : ℤ) * q) ^ 2)) =
      w x y * eM n (b * (x ^ 2 - x * y + y ^ 2))
    rw [h.2, e, eM_add_mul hn]

/-- Translating the argument by a rational number twists the terms. -/
lemma tt_add_rat {n : ℕ} (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) (p : ℤ × ℤ) :
    tt τ' p = eM n (b * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)) * tt σ p := by
  unfold tt
  rw [eM_eq_ee, mul_left_comm, ← ee_add, h]
  congr 2
  push_cast
  ring

/-- Translating the argument by a rational number twists the weight. -/
lemma Th_add_rat {n : ℕ} (w : ℤ → ℤ → ℂ) (b : ℤ) (σ τ' : ℂ) (h : τ' = (b : ℂ) / n + σ) :
    Th w τ' = Th (fun x y => w x y * eM n (b * (x ^ 2 - x * y + y ^ 2))) σ := by
  unfold Th
  refine tsum_congr fun p => ?_
  rw [tt_add_rat b σ τ' h p]
  ring

/-- The theta series is invariant under the translations by integers. -/
lemma Th_add_int (w : ℤ → ℤ → ℂ) (τ : ℂ) (k : ℤ) : Th w (τ + k) = Th w τ := by
  rw [Th_add_rat (n := 1) w k τ (τ + k) (by push_cast; ring)]
  unfold Th
  refine tsum_congr fun p => ?_
  have e : eM 1 (k * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)) = 1 := by
    have h1 := eM_mul_self (M := 1) one_pos (k * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2))
    rw [Nat.cast_one, one_mul] at h1
    exact h1
  show w p.1 p.2 * eM 1 (k * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)) * tt τ p = w p.1 p.2 * tt τ p
  rw [e, mul_one]

/-- The theta series of a bounded weight decays exponentially at infinity. -/
lemma Th_decay {W : ℤ → ℤ → ℂ} {C : ℝ} (hC : ∀ x y : ℤ, ‖W x y‖ ≤ C) {τ : ℂ}
    (hτ : 1 ≤ τ.im) :
    ‖Th W τ‖ ≤ C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have hs : HasSum (fun p : ℤ × ℤ => C * ‖tt I p‖ * Real.exp (-2 * π * (τ.im - 1)))
      (C * (∑' p : ℤ × ℤ, ‖tt I p‖) * Real.exp (-2 * π * (τ.im - 1))) :=
    (((summable_tt hI).norm.hasSum).mul_left C).mul_right _
  refine tsum_of_norm_bounded hs fun p => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) hC0
  rw [norm_tt, norm_tt]
  by_cases hp : p.1 = 0 ∧ p.2 = 0
  · rw [hp.1, hp.2]
    simp
  · rw [mul_assoc ‖(p.1 : ℂ) + (p.2 : ℂ) * om‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ((p.1 : ℂ) + (p.2 : ℂ) * om))
    rw [Real.exp_le_exp]
    have h1 : (1 : ℤ) ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
      have h2 : 0 < p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
        by_cases h0 : p.2 = 0
        · have h3 : p.1 ≠ 0 := fun h => hp ⟨h, h0⟩
          have h4 := sq_pos_iff.mpr h3
          rw [h0]
          linarith
        · have h4 := sq_pos_iff.mpr h0
          nlinarith [sq_nonneg (2 * p.1 - p.2)]
      linarith
    have h1' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
      exact_mod_cast h1
    simp only [I_im]
    have h3 : 0 < 2 * π := by positivity
    have h4 : 0 ≤ ((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 - 1) * (τ.im - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Invariance of the theta series** under `Γ₀(3 m²)`: the transformation under a matrix
`[[a, b], [3 m² c, n]]` of determinant one, `n > 0`, given the Gauss sum modulo `n`. -/
theorem Th_transform {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = chi3 d * φ x y)
    (a b c : ℤ) (n : ℕ) (hn : 0 < n) (hdet : a * n - b * (3 * (m : ℤ) ^ 2 * c) = 1)
    (hG : QE n (b * (m : ℤ) ^ 2) = chi3 (n : ℤ) * (n : ℂ))
    {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (h : τ' * ((3 * (m : ℂ) ^ 2 * c) * τ + n) = a * τ + b) :
    Th φ τ' = ((3 * (m : ℂ) ^ 2 * c) * τ + n) ^ 2 * Th φ τ := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hdetC : (a : ℂ) * n - b * (3 * (m : ℂ) ^ 2 * c) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (3 * (m : ℂ) ^ 2 * c) * τ + n := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - (3 * (m : ℂ) ^ 2 * c) * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (b : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (b : ℂ) / n = (((b : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = τ := by
    have h1 : (τ' - (b : ℂ) / n) * (n * D) = (τ' * D) * n - b * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination τ * hdetC
  have hσ0 : σ ≠ 0 := ne_zero_of_im_pos hσim
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := ⟨a, -(3 * m * b * c), by linear_combination hdet⟩
  have hcop : Nat.Coprime m n := Nat.isCoprime_iff_coprime.mp hcopZ.symm
  have hdvd : (n : ℤ) ∣ 3 * (b * (m : ℤ) ^ 2) * c + 1 := ⟨a, by linear_combination -hdet⟩
  have hεn : ∀ x y : ℤ, φ ((n : ℤ) * x) ((n : ℤ) * y) = chi3 (n : ℤ) * φ x y := hε n hcopZ
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (b * (x ^ 2 - x * y + y ^ 2))) σ :=
    Th_add_rat φ b σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn b) hσim
  have e1 : -1 / (3 * ((m * n : ℕ) : ℂ) ^ 2 * σ) =
      ((-c : ℤ) : ℂ) / n + -1 / (3 * (m : ℂ) ^ 2 * τ) := by
    have hσ' : σ = τ / (n * D) := by
      rw [eq_div_iff (mul_ne_zero hnC hD0)]
      exact hσ
    rw [hσ']
    push_cast
    field_simp
    rw [hD]
    ring
  have s3 : Th (fun x y => FT (m * n) (fun x y => φ x y * eM n (b * (x ^ 2 - x * y + y ^ 2)))
        (-y) x) (-1 / (3 * ((m * n : ℕ) : ℂ) ^ 2 * σ)) =
        n * Th (fun x y => FT m φ (-y) x) (-1 / (3 * (m : ℂ) ^ 2 * τ)) := by
    unfold Th
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [tt_add_rat (-c) _ _ e1 p]
    have h1 := FT_twist hm hn hcop hφ (chi3 (n : ℤ)) hεn (chi3_mul_self _) b c hdvd hG
      (-p.2) p.1
    have e2 : -c * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) =
        -(c * ((-p.2) ^ 2 + -p.2 * p.1 + p.1 ^ 2)) := by ring
    rw [e2]
    linear_combination tt (-1 / (3 * (m : ℂ) ^ 2 * τ)) p * h1
  have s4 := Th_inversion hm hφ hτ
  rw [s1, s2, s3, s4]
  have hτ2 : τ ^ 2 = σ ^ 2 * (n * D) ^ 2 := by
    rw [← hσ]
    ring
  rw [hτ2]
  push_cast
  field_simp

/-- **Decay at the cusps**: the theta series transformed by a matrix `[[a, b], [c, d]]` of
determinant one with `c > 0` decays exponentially. -/
theorem Th_cusp_pos {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 3 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (3 * (m : ℝ) ^ 2) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  have hn : 0 < n := by exact_mod_cast hc
  obtain ⟨C, hC⟩ := FT_bounded (m * n) (fun x y => φ x y * eM n (a * (x ^ 2 - x * y + y ^ 2)))
  refine ⟨1 / (3 * (m : ℝ) ^ 3 * n) * (C * ∑' p : ℤ × ℤ, ‖tt I p‖), fun τ τ' hτ hτ' h => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdetC : (a : ℂ) * d - b * n = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ℂ) hdet
    push_cast at h1
    exact h1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (((n : ℤ) : ℂ)) * τ + d := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [Int.cast_natCast] at hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    have h1 : (a : ℂ) * D - n * (a * τ + b) = 1 := by
      rw [hD]
      linear_combination hdetC
    rw [h0, ← h] at h1
    simp at h1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = τ' - (a : ℂ) / n := ⟨_, rfl⟩
  have hσim : 0 < σ.im := by
    have e : (a : ℂ) / n = (((a : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [hσdef, Complex.sub_im, e, Complex.ofReal_im, sub_zero]
    exact hτ'
  have hσ : σ * (n * D) = -1 := by
    have h1 : (τ' - (a : ℂ) / n) * (n * D) = (τ' * D) * n - a * D := by
      field_simp
    rw [hσdef, h1, h, hD]
    linear_combination -hdetC
  have hσ' : σ = -1 / (n * D) := by
    rw [eq_div_iff (mul_ne_zero hnC hD0)]
    exact hσ
  have s1 : Th φ τ' = Th (fun x y => φ x y * eM n (a * (x ^ 2 - x * y + y ^ 2))) σ :=
    Th_add_rat φ a σ τ' (by rw [hσdef]; ring)
  have s2 := Th_inversion (Nat.mul_pos hm hn) (hφ.twist hn a) hσim
  have e1 : -1 / (3 * ((m * n : ℕ) : ℂ) ^ 2 * σ) = D / (3 * (m : ℂ) ^ 2 * n) := by
    rw [hσ']
    push_cast
    field_simp
  have him : (D / (3 * (m : ℂ) ^ 2 * n)).im = τ.im / (3 * (m : ℝ) ^ 2) := by
    have e : D / (3 * (m : ℂ) ^ 2 * n) =
        ((1 / (3 * (m : ℝ) ^ 2) : ℝ) : ℂ) * τ + (((d : ℝ) / (3 * (m : ℝ) ^ 2 * n) : ℝ) : ℂ) := by
      rw [hD]
      push_cast
      field_simp
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    ring
  have hge : 1 ≤ (D / (3 * (m : ℂ) ^ 2 * n)).im := by
    rw [him, le_div_iff₀ (by positivity)]
    linarith
  have s3 := Th_decay (W := fun x y => FT (m * n)
    (fun x y => φ x y * eM n (a * (x ^ 2 - x * y + y ^ 2))) (-y) x) (fun x y => hC (-y) x) hge
  have e2 : ‖-(1 / (3 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2))‖ =
      1 / (3 * (m : ℝ) ^ 3 * n) * ‖D‖ ^ 2 := by
    have h1 : -(1 / (3 * ((m * n : ℕ) : ℂ) ^ 3 * σ ^ 2)) = -(D ^ 2 / (3 * (m : ℂ) ^ 3 * n)) := by
      rw [hσ']
      push_cast
      field_simp
    rw [h1, norm_neg, norm_div, norm_pow, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    ring
  rw [him] at s3
  rw [s1, s2, e1, norm_mul, e2]
  refine (mul_le_mul_of_nonneg_left s3 (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Decay at the cusps**, for a matrix with `c ≠ 0`. -/
theorem Th_cusp {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ∃ K : ℝ, ∀ τ τ' : ℂ, 3 * (m : ℝ) ^ 2 ≤ τ.im → 0 < τ'.im →
      τ' * ((c : ℂ) * τ + d) = a * τ + b →
      ‖Th φ τ'‖ ≤ K * ‖(c : ℂ) * τ + d‖ ^ 2 *
        Real.exp (-2 * π * (τ.im / (3 * (m : ℝ) ^ 2) - 1)) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨K, hK⟩ := Th_cusp_pos hm hφ (-a) (-b) (-c) (-d)
      (by rw [neg_mul_neg, neg_mul_neg]; exact hdet) (by linarith)
    refine ⟨K, fun τ τ' hτ hτ' h => ?_⟩
    have h' : τ' * (((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        ((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ) := by
      push_cast
      linear_combination -h
    have h1 := hK τ τ' hτ hτ' h'
    have e : ‖((-c : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)‖ = ‖(c : ℂ) * τ + d‖ := by
      rw [← norm_neg ((c : ℂ) * τ + d)]
      congr 1
      push_cast
      ring
    rwa [e] at h1
  · exact Th_cusp_pos hm hφ a b c d hdet hpos

/-! ## Stage 6: the cusp form -/

open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups Manifold

/-- The theta series as a function on the upper half plane. -/
noncomputable def fTh (φ : ℤ → ℤ → ℂ) (τ : ℍ) : ℂ := 1 / 6 * Th φ (τ : ℂ)

/-- The theta series of a bounded weight is holomorphic on the upper half plane. -/
lemma differentiableOn_Th {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    DifferentiableOn ℂ (Th φ) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC⟩ := hb
  intro z hz
  have hz' : 0 < z.im := hz
  have hT : 0 < z.im / 2 := by positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by
    show z.im / 2 < z.im
    linarith
  have hIim : (I * ((z.im / 2 : ℝ) : ℂ)).im = z.im / 2 := by simp
  have hI : 0 < (I * ((z.im / 2 : ℝ) : ℂ)).im := by rw [hIim]; exact hT
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' p : ℤ × ℤ, φ p.1 p.2 * tt w p)
      {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ × ℤ => C * ‖tt (I * ((z.im / 2 : ℝ) : ℂ)) p‖)
      ((summable_tt hI).norm.mul_left C) (fun p => ?_) hU (fun p w hw => ?_)
    · unfold tt ee
      fun_prop
    · rw [norm_mul]
      refine mul_le_mul (hC _ _) (norm_tt_le ?_ p) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0 0))
      rw [hIim]
      exact le_of_lt hw
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- The theta series of a bounded weight is holomorphic. -/
lemma mdiff_fTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fTh φ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 / 6 * Th φ z) {z : ℂ | 0 < z.im} :=
    (differentiableOn_Th hb).const_mul _
  refine h.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, fTh]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- A function on the upper half plane bounded by a decaying exponential of the imaginary part
vanishes at infinity. -/
lemma isZero_of_exp_bound (g : ℍ → ℂ) (K A κ κ₀ : ℝ) (hκ : 0 < κ)
    (h : ∀ z : ℍ, A ≤ z.im → ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀)) : IsZeroAtImInfty g := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨max A ((κ₀ - Real.log (ε / (|K| + 1))) / κ), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 : (κ₀ - Real.log (ε / (|K| + 1))) / κ ≤ z.im := (le_max_right _ _).trans hz
  have h3 : -κ * z.im + κ₀ ≤ Real.log (ε / (|K| + 1)) := by
    rw [div_le_iff₀ hκ] at h2
    linarith
  have h4 : Real.exp (-κ * z.im + κ₀) ≤ ε / (|K| + 1) := by
    calc Real.exp (-κ * z.im + κ₀) ≤ Real.exp (Real.log (ε / (|K| + 1))) :=
          Real.exp_le_exp.mpr h3
      _ = ε / (|K| + 1) := Real.exp_log (by positivity)
  calc ‖g z‖ ≤ K * Real.exp (-κ * z.im + κ₀) := h1
    _ ≤ (|K| + 1) * Real.exp (-κ * z.im + κ₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left h4 hK.le
    _ = ε := by field_simp

/-- The theta series of a bounded weight vanishes at infinity. -/
lemma fTh_zero {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) :
    IsZeroAtImInfty (fTh φ) := by
  obtain ⟨C, hC⟩ := hb
  refine isZero_of_exp_bound (fTh φ) (1 / 6 * (C * ∑' p : ℤ × ℤ, ‖tt I p‖)) 1 (2 * π) (2 * π)
    (by positivity) fun z hz => ?_
  have h := Th_decay hC (τ := (z : ℂ)) hz
  have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  have e2 : -(2 * π) * z.im + 2 * π = -2 * π * ((z : ℂ).im - 1) := by
    rw [UpperHalfPlane.coe_im]
    ring
  unfold fTh
  rw [norm_mul, e, e2]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans (le_of_eq ?_)
  ring

lemma det_SL2 (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h1 := γ.det_coe
  rw [Matrix.det_fin_two] at h1
  exact h1

lemma smul_rel (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ) := by
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have e : ((γ • z : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [e, div_mul_cancel₀ _ hden]

lemma slash_fTh_apply (φ : ℤ → ℤ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fTh φ) ∣[(2 : ℤ)] γ) z = 1 / 6 * Th φ ((γ • z : ℍ) : ℂ) *
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) := by
  rw [ModularForm.SL_slash_apply]
  simp [denom, fTh]

/-- The theta series vanishes at all cusps. -/
lemma fTh_slash_zero {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((fTh φ) ∣[(2 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    refine UpperHalfPlane.IsZeroAtImInfty.slash 2 ?_ (fTh_zero (hφ.bounded hm))
    simp [hc]
  · obtain ⟨K, hK⟩ := Th_cusp hm hφ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_SL2 γ) hc
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine isZero_of_exp_bound _ (1 / 6 * K) (3 * (m : ℝ) ^ 2) (2 * π / (3 * (m : ℝ) ^ 2))
      (2 * π) (by positivity) fun z hz => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [denom] using h1
    have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hden
    have h1 := hK (z : ℂ) ((γ • z : ℍ) : ℂ) hz (γ • z).im_pos (smul_rel γ z)
    have e : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    have e2 : -(2 * π / (3 * (m : ℝ) ^ 2)) * z.im + 2 * π =
        -2 * π * ((z : ℂ).im / (3 * (m : ℝ) ^ 2) - 1) := by
      rw [UpperHalfPlane.coe_im]
      ring
    rw [slash_fTh_apply, norm_mul, norm_mul, e, norm_zpow, zpow_neg, e2]
    have e3 : ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ (2 : ℤ) =
        ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ ^ 2 := by norm_cast
    rw [e3]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- The theta series is invariant under `Γ₀(3 m²)` in weight two. After a translation the
lower right entry of the matrix is a prime `p > 3` (primes in arithmetic progressions). -/
lemma fTh_slash {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = chi3 d * φ x y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (3 * m ^ 2)) :
    (fTh φ) ∣[(2 : ℤ)] γ = fTh φ := by
  funext z
  have hdet := det_SL2 γ
  obtain ⟨c, hc⟩ : ((3 * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hc' : γ 1 0 = 3 * (m : ℤ) ^ 2 * c := by
    rw [hc]
    push_cast
    ring
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have h1 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [denom] using h1
  have hrel := smul_rel γ z
  have hcC : ((γ 1 0 : ℤ) : ℂ) = 3 * (m : ℂ) ^ 2 * c := by
    rw [hc']
    push_cast
    ring
  have key : Th φ ((γ • z : ℍ) : ℂ) =
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Th φ (z : ℂ) := by
    by_cases h0 : γ 1 0 = 0
    · -- a translation, up to sign
      rw [h0, mul_zero, sub_zero] at hdet
      rw [h0, Int.cast_zero, zero_mul, zero_add] at hrel ⊢
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hrel
        rw [h2]
        have e : ((γ • z : ℍ) : ℂ) = (z : ℂ) + ((γ 0 1 : ℤ) : ℂ) := by
          push_cast at hrel
          linear_combination hrel
        rw [e, Th_add_int]
        push_cast
        ring
      · rw [h1, h2] at hrel
        rw [h2]
        have e : ((γ • z : ℍ) : ℂ) = (z : ℂ) + ((-γ 0 1 : ℤ) : ℂ) := by
          push_cast at hrel ⊢
          linear_combination -hrel
        rw [e, Th_add_int]
        push_cast
        ring
    · -- a prime in the progression of the lower right entry modulo the lower left one
      have hq : (γ 1 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
      have hcop : IsCoprime (γ 1 1) ((γ 1 0).natAbs : ℤ) := by
        have h1 : IsCoprime (γ 1 1) (γ 1 0) := ⟨γ 0 0, -γ 0 1, by linear_combination hdet⟩
        rcases Int.natAbs_eq (γ 1 0) with h2 | h2
        · rw [← h2]
          exact h1
        · have h3 : ((γ 1 0).natAbs : ℤ) = -γ 1 0 := by linarith
          rw [h3]
          exact h1.neg_right
      obtain ⟨p, hp3, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 3 hq hcop
      obtain ⟨k, hk⟩ : γ 1 0 ∣ γ 1 1 - (p : ℤ) := Int.natAbs_dvd.mp hmod.dvd
      have : Fact p.Prime := ⟨hp⟩
      have hdet' : γ 0 0 * (p : ℤ) - (γ 0 1 - k * γ 0 0) * (3 * (m : ℤ) ^ 2 * c) = 1 := by
        linear_combination hdet - γ 0 0 * hk + (γ 0 1 - k * γ 0 0) * hc'
      have hpk : ¬ (p : ℤ) ∣ (γ 0 1 - k * γ 0 0) * (m : ℤ) ^ 2 := by
        rintro ⟨t, ht⟩
        have h1 : (p : ℤ) ∣ 1 := ⟨γ 0 0 - t * (3 * c), by linear_combination -hdet' - 3 * c * ht⟩
        have h2 := Int.le_of_dvd one_pos h1
        have h3 : (3 : ℤ) < p := by exact_mod_cast hp3
        linarith
      have hG := QE_prime (by omega) (by omega) _ hpk
      have hz1 : 0 < ((z : ℂ) + (k : ℂ)).im := by
        rw [Complex.add_im, Complex.intCast_im, add_zero]
        exact z.im_pos
      have hkC : ((γ 1 1 : ℤ) : ℂ) = (p : ℂ) + 3 * (m : ℂ) ^ 2 * c * k := by
        have h1 := congrArg (Int.cast : ℤ → ℂ) hk
        push_cast at h1
        rw [hcC] at h1
        linear_combination h1
      have h1 := Th_transform hm hφ hε (γ 0 0) (γ 0 1 - k * γ 0 0) c p hp.pos hdet' hG hz1
        (γ • z).im_pos
        (by
          rw [hcC, hkC] at hrel
          push_cast
          linear_combination hrel)
      rw [h1, Th_add_int, hcC, hkC]
      ring
  rw [slash_fTh_apply, key]
  unfold fTh
  have e : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (-2 : ℤ) =
      ((((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [e]
  field_simp

/-- The cusp form of weight two and level `Γ₀(3 m²)` attached to the weight `φ`. -/
noncomputable def cuspTh {m : ℕ} (hm : 0 < m) {φ : ℤ → ℤ → ℂ} (hφ : Per m φ)
    (hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = chi3 d * φ x y) :
    CuspForm ((CongruenceSubgroup.Gamma0 (3 * m ^ 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
    where
  toFun := fTh φ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact fTh_slash hm hφ hε γ hγ
  holo' := mdiff_fTh (hφ.bounded hm)
  zero_at_cusps' := by
    intro c hc
    have : NeZero (3 * m ^ 2) := ⟨by positivity⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact fTh_slash_zero hm hφ γ

/-- The coefficients of the theta series. -/
noncomputable def coeffTh (φ : ℤ → ℤ → ℂ) (n : ℕ) : ℂ :=
  (∑' p : ℤ × ℤ, if p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (n : ℤ) then
    φ p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * om) else 0) / 6

/-- The expansion of the theta series in powers of `exp (2 π i τ)`. -/
lemma hasSum_coeffTh {φ : ℤ → ℤ → ℂ} (hb : ∃ C : ℝ, ∀ x y : ℤ, ‖φ x y‖ ≤ C) (τ : ℍ) :
    HasSum (fun n : ℕ => coeffTh φ n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (fTh φ τ) := by
  classical
  have h0 : HasSum (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p) (Th φ τ) :=
    (summable_Th hb τ.im_pos).hasSum
  have h1 := h0.tsum_fiberwise (fun p : ℤ × ℤ => (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat)
  have h2 := h1.mul_left (1 / 6 : ℂ)
  refine h2.congr_fun fun n => ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ => (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)]
  have key : ∀ p : ℤ × ℤ,
      (((fun p : ℤ × ℤ => (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat) ⁻¹' {n}).indicator
        (fun p : ℤ × ℤ => φ p.1 p.2 * tt (τ : ℂ) p)) p =
      (if p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (n : ℤ) then
        φ p.1 p.2 * ((p.1 : ℂ) + (p.2 : ℂ) * om) else 0) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    intro p
    have hnn : 0 ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
      nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]
    by_cases h : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (n : ℤ)
    · have hmem : p ∈ (fun p : ℤ × ℤ => (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        show (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat = n
        rw [h, Int.toNat_natCast]
      rw [Set.indicator_of_mem hmem, if_pos h]
      have e : tt (τ : ℂ) p = ((p.1 : ℂ) + (p.2 : ℂ) * om) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
        unfold tt ee Function.Periodic.qParam
        rw [← Complex.exp_nat_mul]
        congr 2
        have h3 : (p.1 : ℂ) ^ 2 - (p.1 : ℂ) * (p.2 : ℂ) + (p.2 : ℂ) ^ 2 = (n : ℂ) := by
          exact_mod_cast h
        rw [h3]
        simp
        ring
      rw [e]
      ring
    · have hmem : p ∉ (fun p : ℤ × ℤ => (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat) ⁻¹' {n} := by
        intro hp
        apply h
        have h3 : (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).toNat = n := hp
        rw [← h3, Int.toNat_of_nonneg hnn]
      rw [Set.indicator_of_notMem hmem, if_neg h, zero_mul]
  rw [tsum_congr key, tsum_mul_right]
  unfold coeffTh
  rw [smul_eq_mul]
  ring

/-- A weight with the two elementary periods `m` is periodic of period `m`. -/
lemma per_of_step {m : ℕ} {φ : ℤ → ℤ → ℂ}
    (h : ∀ x y : ℤ, φ (x + m) y = φ x y ∧ φ x (y + m) = φ x y) : Per m φ := by
  intro a b q
  refine Int.induction_on q ?_ ?_ ?_
  · simp
  · intro i ih
    have e1 : a + (m : ℤ) * ((i : ℤ) + 1) = (a + (m : ℤ) * i) + m := by ring
    have e2 : b + (m : ℤ) * ((i : ℤ) + 1) = (b + (m : ℤ) * i) + m := by ring
    rw [e1, e2, (h _ _).1, (h _ _).2]
    exact ih
  · intro i ih
    have e1 : a + (m : ℤ) * (-(i : ℤ)) = (a + (m : ℤ) * (-(i : ℤ) - 1)) + m := by ring
    have e2 : b + (m : ℤ) * (-(i : ℤ)) = (b + (m : ℤ) * (-(i : ℤ) - 1)) + m := by ring
    rw [e1, e2, (h _ _).1, (h _ _).2] at ih
    exact ih

/-- **The theta series of the hexagonal lattice is a cusp form**, with its level. For a weight
`φ` on `ℤ[ω]` (the point `(x, y)` stands for `x + y ω`) of period `m` which is multiplied by the
quadratic character modulo `3` under multiplication by the rational integers prime to `m`, the
series `(1/6) ∑ φ(z) z q ^ N(z)` is a cusp form of weight two and level `Γ₀(3 m²)`. -/
theorem theta_eisenstein_level (m : ℕ) (hm : 0 < m) (φ : ℤ → ℤ → ℂ)
    (hper : ∀ x y : ℤ, φ (x + m) y = φ x y ∧ φ x (y + m) = φ x y)
    (hχ : ∀ d x y : ℤ, IsCoprime d (m : ℤ) →
      φ (d * x) (d * y) = (if d % 3 = 1 then 1 else -1) * φ x y) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 (3 * m ^ 2)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
        (∑' v : ℤ × ℤ, if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
          φ v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) *
            ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) else 0) / 6 := by
  have hφ : Per m φ := per_of_step hper
  have hε : ∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ℤ, φ (d * x) (d * y) = chi3 d * φ x y :=
    fun d hd x y => hχ d x y hd
  refine ⟨cuspTh hm hφ hε, fun n => ?_⟩
  have hperiod : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 (3 * m ^ 2)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := coeffTh φ) one_pos hperiod
    (f := cuspTh hm hφ hε) (fun τ => hasSum_coeffTh (hφ.bounded hm) τ) n
  rw [← h1]
  rfl

/-- **The theta series of the hexagonal lattice is a cusp form**, in the form used by the
arithmetic of the curves `y² = x³ + B`: the level `N = 3 m²` has the prime divisors of `m`. -/
theorem theta_eisenstein : ∀ (m : ℕ), 0 < m → 3 ∣ m → ∀ φ : ℤ → ℤ → ℂ,
    (∀ x y : ℤ, φ (x + m) y = φ x y ∧ φ x (y + m) = φ x y) →
    (∀ d x y : ℤ, IsCoprime d (m : ℤ) →
      φ (d * x) (d * y) = (if d % 3 = 1 then 1 else -1) * φ x y) →
    ∃ N : ℕ, 0 < N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ m)) ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
          (∑' v : ℤ × ℤ, if v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = (n : ℤ) then
            φ v.1 v.2 * ((v.1 : ℂ) + (v.2 : ℂ) *
              ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2)) else 0) / 6 := by
  intro m hm h3 φ hper hχ
  refine ⟨3 * m ^ 2, by positivity, fun p hp => ⟨fun h => ?_, fun h => ?_⟩,
    theta_eisenstein_level m hm φ hper hχ⟩
  · rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h1]
      exact h3
    · exact hp.dvd_of_dvd_pow h1
  · exact Dvd.dvd.mul_left (Dvd.dvd.pow h two_ne_zero) 3

end OMAStepE

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H1 :=
  OMAStepA.main_of_theta OMAStepE.theta_eisenstein
