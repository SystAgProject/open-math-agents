import FormalConjectures.Millennium.BSD
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Weak BSD from bounds on dyadic samples

Let D(n) denote the cardinality of E(ℚ)/2ⁿE(ℚ). At the arguments 1 + 2⁻ⁿ,
the quantities D(n)‖L(1 + 2⁻ⁿ)‖ distinguish a zero of order below, equal to,
or above the Mordell–Weil rank. H3 excludes orders below the rank by providing
an upper bound infinitely often. H4 excludes orders above the rank by providing
a positive lower bound infinitely often. The index sets can be different.
H1 and H2 supply finite generation and meromorphic continuation.

The group index lemmas from `range_nsmul_pow_succ_le` through
`card_quotient_range_nsmul_pow_succ` are reproduced from
`WeierstrassCurve.Affine.Rat.weakBSD.R1.lean`, by @carterleffen (Apache-2.0).
The dyadic estimate reduction is by @SystAgProject.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

open Filter Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L, HasseWeil.HasMeromorphicContinuation E L

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ B : ℝ, ∃ᶠ n : ℕ in atTop,
      ‖(Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) : ℂ) *
        L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ B

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      c ≤ ‖(Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) : ℂ) *
        L (1 + (2 : ℂ)⁻¹ ^ n)‖

/-- `2ⁿ⁺¹ A ≤ 2ⁿ A`, for any base `m`. -/
lemma range_nsmul_pow_succ_le {A : Type*} [AddCommGroup A] (m n : ℕ) :
    (nsmulAddMonoidHom (α := A) (m ^ (n + 1))).range ≤
      (nsmulAddMonoidHom (α := A) (m ^ n)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨m • y, ?_⟩
  show m ^ n • m • y = m ^ (n + 1) • y
  rw [pow_succ, mul_smul]

/-- `[A : m A] = [A_tors : m A ∩ A_tors] * m ^ rank A` for a finitely generated abelian group. -/
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

/-- The torsion index is nonzero and bounded by the order of the torsion subgroup. -/
lemma relIndex_torsion_bound {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) :
    H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≠ 0 ∧
      H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≤
        Nat.card (Submodule.torsion ℤ A).toAddSubgroup := by
  have hfin0 : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hfin : Finite (Submodule.torsion ℤ A).toAddSubgroup := hfin0
  have hdvd : H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ∣
      Nat.card (Submodule.torsion ℤ A).toAddSubgroup := AddSubgroup.relIndex_dvd_card _ _
  have hpos : 0 < Nat.card (Submodule.torsion ℤ A).toAddSubgroup := Nat.card_pos
  refine ⟨?_, Nat.le_of_dvd hpos hdvd⟩
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hpos.ne' hdvd

/-- A bounded monotone sequence of natural numbers is eventually constant. -/
lemma eventually_const_of_monotone_of_le (τ : ℕ → ℕ) (hmono : Monotone τ) (B : ℕ)
    (hB : ∀ n, τ n ≤ B) : ∃ N, ∀ n, N ≤ n → τ n = τ N := by
  have hbdd : BddAbove (Set.range τ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty τ) hbdd
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  have hle : τ n ≤ sSup (Set.range τ) := le_csSup hbdd ⟨n, rfl⟩
  exact hle.trans (le_of_eq hN.symm)

/-- **Descent growth for finitely generated abelian groups** (no arithmetic input):
`#(A / 2ⁿ⁺¹ A) = 2 ^ rank A * #(A / 2ⁿ A)` for all sufficiently large `n`. -/
theorem card_quotient_range_nsmul_pow_succ {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ Module.finrank ℤ A * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_of_le
    (fun n ↦ (nsmulAddMonoidHom (α := A) (2 ^ n)).range.relIndex
      (Submodule.torsion ℤ A).toAddSubgroup)
    (monotone_nat_of_le_succ fun n ↦ Nat.le_of_dvd
      (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
      (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 n)))
    (Nat.card (Submodule.torsion ℤ A).toAddSubgroup) (fun n ↦ (relIndex_torsion_bound _).2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := index_range_nsmul_eq (A := A) (2 ^ (n + 1))
  have e2 := index_range_nsmul_eq (A := A) (2 ^ n)
  rw [hN (n + 1) (by omega)] at e1
  rw [hN n hn] at e2
  show (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).range.index =
    2 ^ Module.finrank ℤ A * (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index
  rw [e1, e2]
  ring

/-- Independent frequently upper- and lower-bounded samples exclude a pole and
a zero, respectively. The two inequalities need not hold on the same samples. -/
theorem order_zero_of_frequent_sample_bounds {ι : Type*} {l : Filter ι}
    {f : ℂ → ℂ} {x : ℂ} {u : ι → ℂ} (hu : Tendsto u l (𝓝[≠] x))
    {B c : ℝ} (hc : 0 < c) (hupper : ∃ᶠ i in l, ‖f (u i)‖ ≤ B)
    (hlower : ∃ᶠ i in l, c ≤ ‖f (u i)‖) : meromorphicOrderAt f x = 0 := by
  rcases lt_trichotomy (meromorphicOrderAt f x) 0 with h | h | h
  · have hnorm : Tendsto (fun i ↦ ‖f (u i)‖) l atTop :=
      tendsto_norm_cobounded_atTop.comp ((tendsto_cobounded_of_meromorphicOrderAt_neg h).comp hu)
    exact False.elim (hupper ((hnorm.eventually (eventually_gt_atTop B)).mono
      fun _ hi ↦ not_le_of_gt hi))
  · exact h
  · have hnorm : Tendsto (fun i ↦ ‖f (u i)‖) l (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_zero_of_meromorphicOrderAt_pos h).comp hu).norm
    exact False.elim (hlower ((hnorm.eventually (gt_mem_nhds hc)).mono
      fun _ hi ↦ not_le_of_gt hi))

theorem dyadicPoint_tendsto : Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2 : ℂ)⁻¹) (by norm_num)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, .of_forall fun n ↦ ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hp
  · simp

/-- If weights grow eventually by 2^r, an upper bound on infinitely many samples
and a positive lower bound on infinitely many samples identify the order at 1. -/
theorem order_of_dyadic_descent {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    (D : ℕ → ℕ) (r N : ℕ) (hN : D N ≠ 0)
    (hd : ∀ n ≥ N, D (n+1) = 2 ^ r * D n)
    {B c : ℝ} (hc : 0 < c)
    (hup : ∃ᶠ n in atTop, ‖(D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n)‖ ≤ B)
    (hlo : ∃ᶠ n in atTop, c ≤ ‖(D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n)‖) :
    meromorphicOrderAt L 1 = r := by
  let w (n : ℕ) : ℂ := ((2 : ℂ)⁻¹ ^ n) ^ r
  have hw (n : ℕ) : w n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (by norm_num)))
  have hwStep (n : ℕ) : (2 : ℂ)^r * w (n+1) = w n := by
    simp [w, pow_succ (n := n), mul_pow]
  have hconst : ∀ n ≥ N, (D n : ℂ) * w n = (D N : ℂ) * w N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hd k hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm,
        hwStep k, mul_comm, ih]
  let C : ℂ := (D N : ℂ) * w N
  have hC : C ≠ 0 := mul_ne_zero (by exact_mod_cast hN) (hw N)
  let g : ℂ → ℂ := L / ((· - 1) ^ r)
  have hg : ∀ᶠ n in atTop, ‖g (1 + (2 : ℂ)⁻¹ ^ n)‖ =
      ‖(D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n)‖ / ‖C‖ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← norm_div]
    apply congrArg norm
    symm
    change (D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n) / C = L (1 + (2 : ℂ)⁻¹ ^ n) / (1 + (2 : ℂ)⁻¹ ^ n - 1)^r
    have he : (1 + (2 : ℂ)⁻¹ ^ n - 1)^r = w n := by simp [w]
    rw [he, div_eq_div_iff hC (hw n)]
    dsimp only [C]
    rw [← hconst n hn]
    ring
  have hCpos := norm_pos_iff.mpr hC
  have ho : meromorphicOrderAt g 1 = 0 := by
    apply order_zero_of_frequent_sample_bounds dyadicPoint_tendsto
      (B := B / ‖C‖) (c := c / ‖C‖) (div_pos hc hCpos)
    · exact (hup.and_eventually hg).mono fun n ⟨hn, he⟩ ↦ he ▸ div_le_div_of_nonneg_right hn hCpos.le
    · exact (hlo.and_eventually hg).mono fun n ⟨hn, he⟩ ↦ he ▸ div_le_div_of_nonneg_right hn hCpos.le
  change meromorphicOrderAt (L / ((· - 1) ^ r)) 1 = 0 at ho
  rw [meromorphicOrderAt_div hL (by fun_prop), meromorphicOrderAt_pow_id_sub_const] at ho
  cases he : meromorphicOrderAt L 1 with
  | top => simp [he] at ho
  | coe a =>
    simpa [he, ← WithTop.coe_natCast, ← WithTop.coe_sub] using ho

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro hmw hcont hupper hlower E hE
  let := hmw E
  obtain ⟨L, hL⟩ := hcont E
  obtain ⟨B, hB⟩ := hupper E L hL
  obtain ⟨c, hc, hsmall⟩ := hlower E L hL
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  obtain ⟨N, hN⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  have hpos : D N ≠ 0 := by
    change (nsmulAddMonoidHom (α := E.Point) (2 ^ N)).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  exact ⟨L, hL, order_of_dyadic_descent (hL.1 1) D _ N hpos hN hc hB hsmall⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
