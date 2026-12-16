import Mathlib

/-!
# Barrier-top jets, the scaled variable Λ, and the completion-free local formula for Δf

Setting.  Membrane (Laplace–Beltrami) operator on a surface of revolution with a quartic (A₃) throat
  r(z) = 1 + c₄ z⁴ (1 + d₆ z² + d₈ z⁴) + O(z¹⁰).
In angular channel m the Liouville potential near the throat is m²/r² + V_geom, V_geom = 6 c₄ z² + O(z⁴).
For a doublet at depth δ = m² − E below the barrier top, Θ is the tunnelling exponent and
  Δf := Θ_exact − (S + ΔS_R + δS_geom + f(S))
is the part not captured by the jet model.  The numerical result formalised here is the reduction
  Δf ≈ a₁(Λ) ε₆ + a₂(Λ) ε₆² + b₁(Λ) ε₈ + c₂(Λ) ε₂,
  Λ = δ^{3/4} / (2 m² c₄)^{1/4},   a² = √(δ / (2 m² c₄)),
  ε₆ = d₆ a²,   ε₈ = (d₈ − 3c₄/2) a⁴,   ε₂ = 6 c₄ a² / δ,
with a₁, a₂, b₁, c₂ universal functions obtained once from the scaled barrier
  −v″ + Λ² (1 − x⁴ − ε₆ x⁶ − ε₈ x⁸ + ε₂ x²) v = 0.

The section numbers below refer to the Claude Doc "Proof programme: doublet splittings to throat jets"
(created 2026-12-14, updated 2026-12-15), which states items 1–4 exactly and proves what is proved there
in prose.

## Proved in this file (no `sorry`, no axioms beyond Mathlib; NOT yet compiled, see Status)
* `liouville_jet`  — exact identity for m²/r²: its z⁴, z⁶, z⁸ coefficients are −κ, −κ d₆, −κ (d₈ − 3c₄/2),
  with an explicit O(z¹⁰) remainder.  This is where ε₈ = (d₈ − 3c₄/2) a⁴ comes from.
* `lam_sq`, `leading_action` — Λ² = δ a², and the pure-quartic action between the turning points is J·Λ.
* `pair_relations` — the exact (non-linearised) doublet relations used by the near-top estimator.
* `asym_relation_stable` — cos χ = cos ψ cos η  ⇔  sin²(χ/2) = sin²(ψ/2) + cos ψ · sin²(η/2).
* `first_order_remainder`, `deltaF_reduction` — if the universal function F(Λ, ·) vanishes at ε = 0 (pure
  quartic) and is differentiable with a Lipschitz derivative near 0, then
    |Δf − (a₁ε₆ + a₂ε₆² + b₁ε₈ + c₂ε₂)| ≤ ρ + K‖ε‖² + |a₂| ε₆²,
  where a₁, b₁, c₂ are *defined* as the partial derivatives of F at ε = 0 and ρ is the locality remainder.
* `deltaF_reduction_rate` — the same with the locality remainder at rate ρ = K/m² (Lemma 7.3).  This does
  not give an m⁻² bound on Δf: the other two terms are O(m^(−4/3)) (see `LocalReductionRate`).
* `model_separates`, `data_separates` — Theorem 3a (section 6): from Mathlib's `ApproximatesLinearOn`,
  distinct parameters give model data at least (σ − c)‖p − q‖ apart, and exact data within ε of the model
  at least (σ − c)‖p − q‖ − 2ε apart.
* `component_bound`, `item3_from_item1` — Corollary 3c (section 6): from Kantorovich's conclusion and
  item 1's bound on the model error, each component of the parameter error is explicitly bounded.

## NOT proved here (explicit hypotheses or plain definitions)
* existence, differentiability and the Lipschitz bound of F — needs a formal theory of the scattering
  problem for −v″ + U v = 0 (structure `ScaledBarrier`).  In prose, section 7 proves the pure-quartic part
  (Lemma 7.2: the connection data are real-analytic in Λ, from Sibuya's theorem); differentiability in ε
  is open and needs a cutoff (Lemma 7.4);
* locality: the Δf of an actual throat equals F(Λ, ε) up to ρ (`LocalReduction`), with ρ = K/m²
  (`LocalReductionRate`).  This is item 1's open core (section 7, Lemma 7.3).  Measured (section 4): the
  full model's error falls as m⁻², fitted exponent 1.78–2.08 at S = 3, 10 and 14 for m = 320–1280, and
  more slowly at S = 7 (unexplained);
* Newton–Kantorovich: Mathlib has no such theorem, so Theorem 3b enters as `KantorovichConclusion`;
  section 6 proves it in prose from Ortega (1968).  Its numerical hypotheses are not certified;
* the values of a₁, a₂, b₁, c₂ and their large-S limits (`LargeSConsistency`), obtained numerically and
  cross-checked against an independent fourth-order WKB contour calculation.  a₂ was not cross-checked.

Status (2026-12-15): first compiled by an independent run against Lean 4.37.0 (commit 8ace68f1) and
Mathlib rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a (inputRev v4.37.0).  That compile gave 3 errors and
no others: `liouville_jet` (ring left an inverse after field_simp), `leading_action` (a `ring` after
`field_simp` had nothing to do) and `deltaF_reduction` (`sq_nonneg _` unified with the wrong factor).
All 12 other theorems checked with only propext, Classical.choice and Quot.sound.  Repair 1 compiled
the fixes to `leading_action` and `deltaF_reduction` cleanly; `liouville_jet` then failed only because
`div_add_div_same` is gone from this Mathlib.  Repair 2 uses `← add_div` instead and has NOT yet been
recompiled.  The identity behind `liouville_jet`'s new proof was checked in exact rational arithmetic.  `ApproximatesLinearOn`
was checked against current Mathlib documentation (December 2026): its definition is
`∀ x ∈ s, ∀ y ∈ s, ‖f x - f y - f' (x - y)‖ ≤ c * ‖x - y‖`.
-/

noncomputable section

namespace BarrierJets

open Real Filter Topology Asymptotics

/-! ## 1. Definitions -/

/-- κ = 2 m² c₄, the quartic coefficient of m²/r² at the throat. -/
def kappa (m c₄ : ℝ) : ℝ := 2 * m ^ 2 * c₄

/-- a² = √(δ/κ): squared turning-point scale of the pure quartic barrier. -/
def aSq (δ m c₄ : ℝ) : ℝ := Real.sqrt (δ / kappa m c₄)

/-- The scaled variable Λ = δ^{3/4} / κ^{1/4}. -/
def Lam (δ m c₄ : ℝ) : ℝ := δ ^ (3 / 4 : ℝ) / kappa m c₄ ^ (1 / 4 : ℝ)

/-- Jet combinations of the throat. -/
def eps6 (δ m c₄ d₆ : ℝ) : ℝ := d₆ * aSq δ m c₄
def eps8 (δ m c₄ d₈ : ℝ) : ℝ := (d₈ - 3 / 2 * c₄) * aSq δ m c₄ ^ 2
def eps2 (δ m c₄ : ℝ) : ℝ := 6 * c₄ * aSq δ m c₄ / δ

/-- The deformation vector (ε₆, ε₈, ε₂). -/
def epsVec (δ m c₄ d₆ d₈ : ℝ) : ℝ × ℝ × ℝ :=
  (eps6 δ m c₄ d₆, eps8 δ m c₄ d₈, eps2 δ m c₄)

/-- The four universal coefficient functions of Λ. -/
structure UniversalCoeffs where
  a₁ : ℝ → ℝ
  a₂ : ℝ → ℝ
  b₁ : ℝ → ℝ
  c₂ : ℝ → ℝ

/-- The completion-free local formula. -/
def deltaFLocal (U : UniversalCoeffs) (δ m c₄ d₆ d₈ : ℝ) : ℝ :=
  U.a₁ (Lam δ m c₄) * eps6 δ m c₄ d₆ + U.a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2
    + U.b₁ (Lam δ m c₄) * eps8 δ m c₄ d₈ + U.c₂ (Lam δ m c₄) * eps2 δ m c₄

/-- J = ∫₋₁¹ √(1 − x⁴) dx  (= 2ϖ/3 ≈ 1.7480384, ϖ the lemniscate constant). -/
def Jconst : ℝ := ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 4)

/-- Jets of a general even barrier potential at its top, in the Liouville variable s:
V(s) = V(0) + g₂ s² − κ s⁴ (1 + e₆ s² + e₈ s⁴) + O(s¹⁰). -/
structure BarrierJet where
  κ : ℝ
  e₆ : ℝ
  e₈ : ℝ
  g₂ : ℝ

/-- Read the jets off the Taylor coefficients of a potential `V` at its top `s = 0`. -/
def BarrierJet.ofPotential (V : ℝ → ℝ) : BarrierJet where
  κ := -(iteratedDeriv 4 V 0) / 24
  e₆ := -(iteratedDeriv 6 V 0 / 720) / (-(iteratedDeriv 4 V 0) / 24)
  e₈ := -(iteratedDeriv 8 V 0 / 40320) / (-(iteratedDeriv 4 V 0) / 24)
  g₂ := iteratedDeriv 2 V 0 / 2

/-- The deformation vector of a general barrier at depth δ. -/
def BarrierJet.eps (j : BarrierJet) (δ : ℝ) : ℝ × ℝ × ℝ :=
  (j.e₆ * Real.sqrt (δ / j.κ), j.e₈ * Real.sqrt (δ / j.κ) ^ 2, j.g₂ * Real.sqrt (δ / j.κ) / δ)

/-- The throat's jets: κ = 2m²c₄, e₆ = d₆, e₈ = d₈ − 3c₄/2 (see `liouville_jet`), g₂ = 6c₄ (from V_geom;
the V_geom expansion itself is not formalised here). -/
def throatJet (m c₄ d₆ d₈ : ℝ) : BarrierJet :=
  { κ := kappa m c₄, e₆ := d₆, e₈ := d₈ - 3 / 2 * c₄, g₂ := 6 * c₄ }

theorem throatJet_eps (δ m c₄ d₆ d₈ : ℝ) :
    (throatJet m c₄ d₆ d₈).eps δ = epsVec δ m c₄ d₆ d₈ := rfl

/-! ## 2. Proved algebraic and analytic facts -/

/-- Exact expansion of the Liouville potential m²/r² for r = 1 + c₄ z⁴ (1 + d₆ z² + d₈ z⁴):
the z⁴, z⁶, z⁸ coefficients are −κ, −κ d₆, −κ (d₈ − 3c₄/2); the remainder is explicit and O(z¹⁰). -/
theorem liouville_jet (m c₄ d₆ d₈ z : ℝ)
    (h : 1 + c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4) ≠ 0) :
    m ^ 2 / (1 + c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4)) ^ 2
      = m ^ 2 - kappa m c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + (d₈ - 3 / 2 * c₄) * z ^ 4)
        + m ^ 2 * (3 * c₄ ^ 2 * z ^ 10
            * (2 * d₆ + (d₆ ^ 2 + 2 * d₈) * z ^ 2 + 2 * d₆ * d₈ * z ^ 4 + d₈ ^ 2 * z ^ 6))
        - m ^ 2 * (4 * (c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4)) ^ 3
            + 3 * (c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4)) ^ 4)
          / (1 + c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4)) ^ 2 := by
  have h2 : (1 + c₄ * z ^ 4 * (1 + d₆ * z ^ 2 + d₈ * z ^ 4)) ^ 2 ≠ 0 := pow_ne_zero 2 h
  unfold kappa
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h2]
  ring

/-- Scaling identity: Λ² = δ · a²  (δ > 0, κ > 0). -/
theorem lam_sq (δ m c₄ : ℝ) (hδ : 0 < δ) (hκ : 0 < kappa m c₄) :
    Lam δ m c₄ ^ 2 = δ * aSq δ m c₄ := by
  unfold Lam aSq
  have h1a : (δ ^ (3 / 4 : ℝ)) ^ 2 = δ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have h1b : δ ^ (3 / 2 : ℝ) = δ * δ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ, Real.rpow_one]
  have h2 : (kappa m c₄ ^ (1 / 4 : ℝ)) ^ 2 = kappa m c₄ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
    norm_num
  rw [div_pow, h1a, h1b, h2, Real.sqrt_eq_rpow, Real.div_rpow hδ.le hκ.le]
  ring

/-- Leading-order action of the pure quartic barrier δ − κ s⁴ between its turning points ±(δ/κ)^{1/4}:
it equals J · Λ.  So Λ is the leading barrier action divided by J. -/
theorem leading_action (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    (∫ s in (-(δ / κ) ^ (1 / 4 : ℝ))..((δ / κ) ^ (1 / 4 : ℝ)), Real.sqrt (δ - κ * s ^ 4))
      = Jconst * (δ ^ (3 / 4 : ℝ) / κ ^ (1 / 4 : ℝ)) := by
  set a := (δ / κ) ^ (1 / 4 : ℝ) with ha
  have hdk : 0 < δ / κ := div_pos hδ hκ
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hdk _
  have ha4 : a ^ 4 = δ / κ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hdk.le]
    norm_num
  -- the integrand after the substitution s = a x
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hpt : ∀ x : ℝ, Real.sqrt (δ - κ * (a * x) ^ 4) = Real.sqrt δ * Real.sqrt (1 - x ^ 4) := by
    intro x
    rw [← Real.sqrt_mul hδ.le, mul_pow, ha4]
    congr 1
    field_simp
  have hint : (∫ x in (-1 : ℝ)..1, Real.sqrt (δ - κ * (a * x) ^ 4)) = Real.sqrt δ * Jconst := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s => Real.sqrt (δ - κ * s ^ 4)) ha_pos.ne' (a := -1) (b := 1)
  simp only [mul_neg, mul_one] at hsub
  rw [hint, smul_eq_mul] at hsub
  -- hsub : √δ * J = a⁻¹ * ∫ s in -a..a, √(δ − κ s⁴)
  have hmain : (∫ s in (-a)..a, Real.sqrt (δ - κ * s ^ 4)) = a * (Real.sqrt δ * Jconst) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  have hpow : a * Real.sqrt δ = δ ^ (3 / 4 : ℝ) / κ ^ (1 / 4 : ℝ) := by
    rw [ha, Real.div_rpow hδ.le hκ.le, Real.sqrt_eq_rpow, div_mul_eq_mul_div, ← Real.rpow_add hδ]
    norm_num
  rw [hmain, ← mul_assoc, hpow]
  ring

/-- Exact pair relations (no linearisation): if the two members of doublet k satisfy
G(E₊) = 2πk + c + χ₊ and G(E₋) = 2πk + c − χ₋ for the smooth mean phase G, then the pair sum gives
χ₊ + χ₋ exactly and the pair mean is shifted by (χ₊ − χ₋)/2. -/
theorem pair_relations (G : ℝ → ℝ) (k c Ep Em χp χm : ℝ)
    (hp : G Ep = 2 * Real.pi * k + c + χp) (hm : G Em = 2 * Real.pi * k + c - χm) :
    χp + χm = G Ep - G Em ∧ (G Ep + G Em) / 2 = 2 * Real.pi * k + c + (χp - χm) / 2 := by
  constructor <;> linarith

theorem sin_sq_half_eq (x : ℝ) : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
  have h := Real.cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [Real.sin_sq, h]
  ring

/-- Cancellation-free form of the asymmetric-doublet relation cos χ = cos ψ cos η
(the left form loses all precision when χ, ψ, η are small in floating point; the right form does not). -/
theorem asym_relation_stable (χ ψ η : ℝ) :
    Real.cos χ = Real.cos ψ * Real.cos η ↔
      Real.sin (χ / 2) ^ 2 = Real.sin (ψ / 2) ^ 2 + Real.cos ψ * Real.sin (η / 2) ^ 2 := by
  rw [sin_sq_half_eq, sin_sq_half_eq, sin_sq_half_eq]
  constructor
  · intro h; linear_combination (-1 / 2 : ℝ) * h
  · intro h; linear_combination (-2 : ℝ) * h

/-- A continuous linear functional on ℝ³ is determined by its values on the basis vectors. -/
theorem clm_triple (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (ε : ℝ × ℝ × ℝ) :
    L ε = L (1, 0, 0) * ε.1 + L (0, 1, 0) * ε.2.1 + L (0, 0, 1) * ε.2.2 := by
  obtain ⟨x, y, z⟩ := ε
  have h : ((x, y, z) : ℝ × ℝ × ℝ)
      = x • ((1, 0, 0) : ℝ × ℝ × ℝ) + y • ((0, 1, 0) : ℝ × ℝ × ℝ) + z • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Triangle inequality in the shape needed below. -/
theorem abs_three_le (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  rw [abs_le]
  have hx := le_abs_self x; have hy := le_abs_self y; have hz := le_abs_self z
  have hx' := neg_abs_le x; have hy' := neg_abs_le y; have hz' := neg_abs_le z
  constructor <;> linarith

/-- First-order Taylor bound with quadratic remainder (mean-value inequality): if F is differentiable on a
ball around 0 and its derivative is K-Lipschitz at 0 there, then |F ε − F 0 − F'(0) ε| ≤ K ‖ε‖². -/
theorem first_order_remainder
    {F : ℝ × ℝ × ℝ → ℝ} {F' : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)} {r K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r, HasFDerivAt F (F' y) y)
    (hLip : ∀ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r, ‖F' y - F' 0‖ ≤ K * ‖y‖)
    (ε : ℝ × ℝ × ℝ) (hε : ‖ε‖ < r) :
    |F ε - F 0 - F' 0 ε| ≤ K * ‖ε‖ ^ 2 := by
  set s := Metric.closedBall (0 : ℝ × ℝ × ℝ) ‖ε‖ with hs_def
  have hsub : s ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hε
  have hconv : Convex ℝ s := convex_closedBall _ _
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ s := Metric.mem_closedBall_self (norm_nonneg ε)
  have hεs : ε ∈ s := Metric.mem_closedBall.2 (by simp)
  have hg : ∀ y ∈ s, HasFDerivWithinAt (fun x => F x - F' 0 x) (F' y - F' 0) s y := by
    intro y hy
    exact ((hF y (hsub hy)).sub (F' 0).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ y ∈ s, ‖F' y - F' 0‖ ≤ K * ‖ε‖ := by
    intro y hy
    have hy' : ‖y‖ ≤ ‖ε‖ := by simpa [hs_def] using hy
    calc ‖F' y - F' 0‖ ≤ K * ‖y‖ := hLip y (hsub hy)
      _ ≤ K * ‖ε‖ := mul_le_mul_of_nonneg_left hy' hK
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun y => F' y - F' 0) hg hb hconv h0 hεs
  simp only [map_zero, sub_zero] at key
  rw [Real.norm_eq_abs] at key
  calc |F ε - F 0 - F' 0 ε| = |F ε - F' 0 ε - F 0| := by congr 1; ring
    _ ≤ K * ‖ε‖ * ‖ε‖ := key
    _ = K * ‖ε‖ ^ 2 := by ring

/-! ## 3. What the scaled barrier problem and the numerics must supply (hypotheses, not proved) -/

/-- The universal function of the parameter-free (scaled) barrier problem.
`F Λ ε` is Δf of the barrier −v″ + Λ²(1 − x⁴ − ε₆x⁶ − ε₈x⁸ + ε₂x²)v = 0 relative to its jet model.
It vanishes for the pure quartic (by the definition of f(S)), and is assumed differentiable near ε = 0
with a Lipschitz derivative.  Constructing F and proving these properties needs ODE scattering theory.
Status (Proof programme, section 7): the pure-quartic connection data are real-analytic in Λ (Lemma 7.2,
from Sibuya's theorem on y″ = (t⁴ + E) y).  Differentiability in ε is open, and F has to be defined with a
cutoff |x| ≤ X, because ε₆x⁶ outgrows x⁴ once |x| ≳ |ε₆|^(-1/2) (Lemma 7.4).  The pipeline uses X = 4.5,
a numerical choice not yet justified.  A proof may need a cutoff X_m = m^θ that depends on m, so `F` will
need a cutoff argument that this structure does not yet have. -/
structure ScaledBarrier where
  F : ℝ → ℝ × ℝ × ℝ → ℝ
  F' : ℝ → ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)
  r : ℝ → ℝ
  K : ℝ → ℝ
  K_nonneg : ∀ Λ, 0 ≤ K Λ
  F_zero : ∀ Λ, F Λ 0 = 0
  hasDeriv : ∀ Λ, ∀ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (r Λ), HasFDerivAt (F Λ) (F' Λ y) y
  lip : ∀ Λ, ∀ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (r Λ), ‖F' Λ y - F' Λ 0‖ ≤ K Λ * ‖y‖

/-- The universal coefficients are the partial derivatives of F at ε = 0.  The second-order coefficient
a₂ is carried along as data: it is an empirical refinement, not determined by F'. -/
def ScaledBarrier.coeffs (P : ScaledBarrier) (a₂ : ℝ → ℝ) : UniversalCoeffs where
  a₁ := fun Λ => P.F' Λ 0 (1, 0, 0)
  a₂ := a₂
  b₁ := fun Λ => P.F' Λ 0 (0, 1, 0)
  c₂ := fun Λ => P.F' Λ 0 (0, 0, 1)

/-- Locality (item 1's open core; established numerically, not proved): the Δf of a throat with jets
(c₄, d₆, d₈) at depth δ in channel m differs from the universal function at (Λ, ε) by at most ρ.
Measured (Proof programme, section 4): the full model's error falls as m⁻² at S = 3, 10 and 14 (at
S = 7 it decays more slowly, unexplained), and its constant depends on the jets beyond d₈.
`LocalReductionRate` states a rate for the locality remainder alone. -/
def LocalReduction (P : ScaledBarrier) (Δf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ρ δ m c₄ d₆ d₈ : ℝ) : Prop :=
  |Δf δ m c₄ d₆ d₈ - P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈)| ≤ ρ

/-- The hypotheses are not vacuous: the zero function satisfies them. -/
def ScaledBarrier.zero : ScaledBarrier where
  F := fun _ _ => 0
  F' := fun _ _ => 0
  r := fun _ => 1
  K := fun _ => 0
  K_nonneg := fun _ => le_refl 0
  F_zero := fun _ => rfl
  hasDeriv := fun _ y _ => hasFDerivAt_const (0 : ℝ) y
  lip := fun _ y _ => by simp

/-! ## 4. The reduction theorem -/

/-- **Reduction of Δf to four universal functions.**  Under the explicit hypotheses above,
|Δf − (a₁ε₆ + a₂ε₆² + b₁ε₈ + c₂ε₂)| ≤ ρ + K‖ε‖² + |a₂| ε₆².
The a₂ term is not claimed to improve the bound; it is an empirical second-order refinement. -/
theorem deltaF_reduction (P : ScaledBarrier) (a₂ : ℝ → ℝ) (Δf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ρ δ m c₄ d₆ d₈ : ℝ) (hloc : LocalReduction P Δf ρ δ m c₄ d₆ d₈)
    (hsmall : ‖epsVec δ m c₄ d₆ d₈‖ < P.r (Lam δ m c₄)) :
    |Δf δ m c₄ d₆ d₈ - deltaFLocal (P.coeffs a₂) δ m c₄ d₆ d₈|
      ≤ ρ + P.K (Lam δ m c₄) * ‖epsVec δ m c₄ d₆ d₈‖ ^ 2
          + |a₂ (Lam δ m c₄)| * eps6 δ m c₄ d₆ ^ 2 := by
  have hT := first_order_remainder (P.K_nonneg (Lam δ m c₄)) (P.hasDeriv (Lam δ m c₄))
    (P.lip (Lam δ m c₄)) (epsVec δ m c₄ d₆ d₈) hsmall
  rw [P.F_zero, sub_zero] at hT
  have hlin := clm_triple (P.F' (Lam δ m c₄) 0) (epsVec δ m c₄ d₆ d₈)
  have hD : deltaFLocal (P.coeffs a₂) δ m c₄ d₆ d₈
      = P.F' (Lam δ m c₄) 0 (epsVec δ m c₄ d₆ d₈) + a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2 := by
    rw [hlin]
    simp only [deltaFLocal, ScaledBarrier.coeffs, epsVec]
    ring
  have hloc' : |Δf δ m c₄ d₆ d₈ - P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈)| ≤ ρ := hloc
  have h1 : |a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2| = |a₂ (Lam δ m c₄)| * eps6 δ m c₄ d₆ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (eps6 δ m c₄ d₆))]
  rw [hD]
  calc |Δf δ m c₄ d₆ d₈ - (P.F' (Lam δ m c₄) 0 (epsVec δ m c₄ d₆ d₈)
          + a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2)|
        = |(Δf δ m c₄ d₆ d₈ - P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈))
            + (P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈) - P.F' (Lam δ m c₄) 0 (epsVec δ m c₄ d₆ d₈))
            - a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2| := by congr 1; ring
    _ ≤ |Δf δ m c₄ d₆ d₈ - P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈)|
          + |P.F (Lam δ m c₄) (epsVec δ m c₄ d₆ d₈) - P.F' (Lam δ m c₄) 0 (epsVec δ m c₄ d₆ d₈)|
          + |a₂ (Lam δ m c₄) * eps6 δ m c₄ d₆ ^ 2| := abs_three_le _ _ _
    _ ≤ ρ + P.K (Lam δ m c₄) * ‖epsVec δ m c₄ d₆ d₈‖ ^ 2
          + |a₂ (Lam δ m c₄)| * eps6 δ m c₄ d₆ ^ 2 := by
        rw [h1]; linarith

/-- **The locality remainder at rate K/m²** (Proof programme, Lemma 7.3; not proved): on a window
`[Λ₁, Λ₂]` of the scaled variable, |Δf − F(Λ, ε)| ≤ K / m² once `m ≥ m₀`.
Caution: this is NOT the full-model error that section 4 measures (exponent 1.78–2.08 at S = 3, 10, 14),
and `deltaF_reduction_rate` below does not yield an m⁻² bound on Δf: with a first-order `F` its
conclusion also carries `K‖ε‖² + |a₂|ε₆²`, which is O(m^(−4/3)) because ‖ε‖ ~ |ε₆| ~ m^(−2/3).  To reach
m⁻², `ScaledBarrier` would need `F` of class C^{2,1} in ε, with a₂ := ½ ∂²F/∂ε₆² at 0 and a cubic
remainder (Lemma 7.1: every omitted term is then O(m⁻²) for bounded x).  Not done. -/
def LocalReductionRate (P : ScaledBarrier) (Δf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Λ₁ Λ₂ K m₀ c₄ d₆ d₈ : ℝ) : Prop :=
  ∀ m δ : ℝ, m₀ ≤ m → 0 < δ → Lam δ m c₄ ∈ Set.Icc Λ₁ Λ₂ →
    LocalReduction P Δf (K / m ^ 2) δ m c₄ d₆ d₈

/-- `deltaF_reduction` with item 1's rate in place of a bare `ρ`. -/
theorem deltaF_reduction_rate (P : ScaledBarrier) (a₂ : ℝ → ℝ) (Δf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Λ₁ Λ₂ K m₀ c₄ d₆ d₈ m δ : ℝ) (hrate : LocalReductionRate P Δf Λ₁ Λ₂ K m₀ c₄ d₆ d₈)
    (hm : m₀ ≤ m) (hδ : 0 < δ) (hΛ : Lam δ m c₄ ∈ Set.Icc Λ₁ Λ₂)
    (hsmall : ‖epsVec δ m c₄ d₆ d₈‖ < P.r (Lam δ m c₄)) :
    |Δf δ m c₄ d₆ d₈ - deltaFLocal (P.coeffs a₂) δ m c₄ d₆ d₈|
      ≤ K / m ^ 2 + P.K (Lam δ m c₄) * ‖epsVec δ m c₄ d₆ d₈‖ ^ 2
          + |a₂ (Lam δ m c₄)| * eps6 δ m c₄ d₆ ^ 2 :=
  deltaF_reduction P a₂ Δf (K / m ^ 2) δ m c₄ d₆ d₈ (hrate m δ hm hδ hΛ) hsmall

/-! ## 5. Large-S consistency (a check against fourth-order WKB; NOT a derivation, NOT proved) -/

def I6 : ℝ := ∫ x in (-1 : ℝ)..1, x ^ 6 / Real.sqrt (1 - x ^ 4)
def K8 : ℝ := ∫ x in (-1 : ℝ)..1, x ^ 8 / Real.sqrt (1 - x ^ 4)

/-- Fourth-order-WKB prediction of the large-S constants:  the response of the fourth-order WKB term
(k₆ = S³ ∂Θ₄/∂ε₆, k₈ = S³ ∂Θ₄/∂ε₈ from the contour integral) plus the shift of the pure-quartic remainder
f(S) ≈ c₃/S³ caused by the change of the classical action.  Numerically k₆ ≈ −0.31123, k₈ ≈ −0.20516,
c₃ ≈ 0.200598, giving A₆ ≈ −0.43497 and A₈ ≈ −0.3126. -/
def wkbA6 (k₆ c₃ : ℝ) : ℝ := k₆ - 3 * c₃ * I6 / (2 * Jconst)
def wkbA8 (k₈ c₃ : ℝ) : ℝ := k₈ - 3 * c₃ * K8 / (2 * Jconst)

/-- The large-S statement that was checked numerically (S = J Λ):
a₁ ~ A₆/S³, b₁ ~ A₈/S³, c₂ ~ C₂/S, with C₂ ≈ −0.0477465 (equal to −3/(20π) to six digits; identified
numerically, not derived).  The exact a₁ minus its fourth-order-WKB value decays like S⁻⁵ (measured).
a₂ is deliberately absent: its large-S limit was not checked.  Needed only to make item 1 uniform beyond
a fixed window of Λ (Proof programme, section 7, step 7); `LocalReductionRate` works on a fixed window. -/
def LargeSConsistency (U : UniversalCoeffs) (A₆ A₈ C₂ : ℝ) : Prop :=
  (U.a₁ ~[atTop] (fun Λ => A₆ / (Jconst * Λ) ^ 3)) ∧
  (U.b₁ ~[atTop] (fun Λ => A₈ / (Jconst * Λ) ^ 3)) ∧
  (U.c₂ ~[atTop] (fun Λ => C₂ / (Jconst * Λ)))

/-! ## 6. Item 3 reduced to item 1 (Proof programme, section 6)

`Prm` is the parameter space (p = (ln C, ln c₄, d₆, d₈)), `Dat` the data space (Θ at the fitted doublets).
Theorem 3a is proved here from Mathlib's `ApproximatesLinearOn`.  Mathlib has no Newton–Kantorovich
theorem, so Theorem 3b enters as the hypothesis `KantorovichConclusion`, and Corollary 3c is proved
from it.  For σ to be a singular value and the κ_j Euclidean row norms, instantiate
`Prm := EuclideanSpace ℝ (Fin 4)` and `Dat := EuclideanSpace ℝ (Fin n)`: plain `Fin n → ℝ` and products
carry the sup norm.  The hypotheses' constants (σ, the Lipschitz constants, ω) are not certified; the
Proof programme, section 6, says what certifying them needs. -/

section Reduction

variable {Prm Dat : Type*} [NormedAddCommGroup Prm] [NormedSpace ℝ Prm]
  [NormedAddCommGroup Dat] [NormedSpace ℝ Dat]

/-- **Theorem 3a, model part.** If the model `M` is approximated on `s` by the linear map `L` with
constant `c` (Mathlib's `ApproximatesLinearOn`), and `L` is bounded below, `σ‖v‖ ≤ ‖L v‖`, then
`(σ - c)‖p - q‖ ≤ ‖M p - M q‖` on `s`.  For the throat, `L = J*`, `σ` is its smallest singular value
and `c = Lρ` on a ball of radius `ρ`.  (For a square system with `L` an equivalence,
`ApproximatesLinearOn.antilipschitzWith` (earlier name `ApproximatesLinearOn.antilipschitz`) gives the
same bound with `σ = ‖L⁻¹‖⁻¹`; here `L` maps ℝ⁴ into a larger data space, so it is not an equivalence.) -/
theorem model_separates {M : Prm → Dat} {L : Prm →L[ℝ] Dat} {s : Set Prm} {c : NNReal} {σ : ℝ}
    (hM : ApproximatesLinearOn M L s c) (hL : ∀ v, σ * ‖v‖ ≤ ‖L v‖)
    {p q : Prm} (hp : p ∈ s) (hq : q ∈ s) :
    (σ - c) * ‖p - q‖ ≤ ‖M p - M q‖ := by
  have h1 : ‖M p - M q - L (p - q)‖ ≤ c * ‖p - q‖ := hM p hp q hq
  have h2 : σ * ‖p - q‖ ≤ ‖L (p - q)‖ := hL (p - q)
  have h3 : ‖L (p - q)‖ ≤ ‖M p - M q‖ + ‖M p - M q - L (p - q)‖ := by
    have h := norm_sub_le (M p - M q) (M p - M q - L (p - q))
    rwa [sub_sub_cancel] at h
  rw [sub_mul]
  linarith

/-- **Theorem 3a, data part.** Exact data `T` within `ε` of the model on `s` keep distinct parameters
at least `(σ - c)‖p - q‖ - 2ε` apart: two throats are told apart once `(σ - c)‖p - q‖ > 2ε`. -/
theorem data_separates {M T : Prm → Dat} {L : Prm →L[ℝ] Dat} {s : Set Prm} {c : NNReal} {σ ε : ℝ}
    (hM : ApproximatesLinearOn M L s c) (hL : ∀ v, σ * ‖v‖ ≤ ‖L v‖)
    (hT : ∀ x ∈ s, ‖T x - M x‖ ≤ ε) {p q : Prm} (hp : p ∈ s) (hq : q ∈ s) :
    (σ - c) * ‖p - q‖ - 2 * ε ≤ ‖T p - T q‖ := by
  have h0 := model_separates hM hL hp hq
  have hTp := hT p hp
  have hTq := hT q hq
  have e : M p - M q = (T p - T q) - (T p - M p) + (T q - M q) := by abel
  have h5 := norm_add_le ((T p - T q) - (T p - M p)) (T q - M q)
  have h6 := norm_sub_le (T p - T q) (T p - M p)
  rw [← e] at h5
  linarith

/-- **Theorem 3b (Newton–Kantorovich), as a hypothesis.** Its conclusion for the normal equations
J(p)ᵀ r(p) = 0: the fitted `phat` lies within `2hη` of the first Newton step `pstar - B R`, where
`B = A⁻¹J*ᵀ`, `R` is the model error at the truth, `η = ‖B R‖` and `h = ωη < 1/2`.  Section 6 proves this
in prose from Ortega (1968); it is not formalised, because Mathlib has no Newton–Kantorovich theorem. -/
def KantorovichConclusion (B : Dat →L[ℝ] Prm) (phat pstar : Prm) (R : Dat) (h η : ℝ) : Prop :=
  ‖phat - (pstar - B R)‖ ≤ 2 * h * η

/-- **Corollary 3c, algebraic core.** Each linear read-out `φ` of the parameter error (one component,
say) is bounded by `‖φ ∘ B‖ ‖R‖` plus the Kantorovich slack. -/
theorem component_bound (B : Dat →L[ℝ] Prm) (φ : Prm →L[ℝ] ℝ) (phat pstar : Prm) (R : Dat)
    (e : ℝ) (hK : ‖phat - (pstar - B R)‖ ≤ e) :
    |φ (phat - pstar)| ≤ ‖φ.comp B‖ * ‖R‖ + ‖φ‖ * e := by
  have hsplit : phat - pstar = (phat - (pstar - B R)) - B R := by abel
  have h1 : ‖φ (phat - (pstar - B R))‖ ≤ ‖φ‖ * ‖phat - (pstar - B R)‖ := φ.le_opNorm _
  have h2 : ‖(φ.comp B) R‖ ≤ ‖φ.comp B‖ * ‖R‖ := (φ.comp B).le_opNorm R
  have h3 : ‖φ‖ * ‖phat - (pstar - B R)‖ ≤ ‖φ‖ * e :=
    mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  have h4 := norm_sub_le (φ (phat - (pstar - B R))) (φ (B R))
  rw [ContinuousLinearMap.comp_apply] at h2
  rw [hsplit, map_sub]
  simp only [Real.norm_eq_abs] at h1 h2 h4
  linarith

/-- **Item 3′ from item 1.** With Kantorovich's conclusion and item 1's bound `‖R‖ ≤ bound` (for
instance `√n · K / m²`), each read-out of the parameter error is explicitly bounded. -/
theorem item3_from_item1 (B : Dat →L[ℝ] Prm) (φ : Prm →L[ℝ] ℝ) (phat pstar : Prm) (R : Dat)
    (h η bound : ℝ) (hK : KantorovichConclusion B phat pstar R h η) (hR : ‖R‖ ≤ bound) :
    |φ (phat - pstar)| ≤ ‖φ.comp B‖ * bound + ‖φ‖ * (2 * h * η) := by
  have h0 := component_bound B φ phat pstar R (2 * h * η) hK
  have h1 : ‖φ.comp B‖ * ‖R‖ ≤ ‖φ.comp B‖ * bound := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  linarith

end Reduction

end BarrierJets

end
