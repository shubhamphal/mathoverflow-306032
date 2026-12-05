module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Defs.Basic

@[expose] public section

namespace Mathoverflow306032

open scoped Matrix.Norms.Elementwise

abbrev MatrixSpace (n : ℕ) : Type :=
  Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ

abbrev TwoForm (n : ℕ) : Type :=
  MatrixSpace n → MatrixSpace n →ₗ[ℝ] MatrixSpace n →ₗ[ℝ] ℝ

abbrev OneForm (n : ℕ) : Type :=
  MatrixSpace n → MatrixSpace n →ₗ[ℝ] ℝ

def IsSymplecticStructure (n : ℕ) (ω : TwoForm n) : Prop :=
  (∀ U V : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => ω X U V)) ∧
    (∀ X U : MatrixSpace n, ω X U U = 0) ∧
    (∀ X U : MatrixSpace n, (∀ V : MatrixSpace n, ω X U V = 0) → U = 0) ∧
    (∀ X U V W : MatrixSpace n,
      fderiv ℝ (fun Y => ω Y V W) X U +
        fderiv ℝ (fun Y => ω Y W U) X V +
        fderiv ℝ (fun Y => ω Y U V) X W = 0)

def IsExactTwoForm (n : ℕ) (ω : TwoForm n) : Prop :=
  ∃ α : OneForm n,
    (∀ U : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => α X U)) ∧
      ∀ X U V : MatrixSpace n,
        ω X U V = fderiv ℝ (fun Y => α Y V) X U - fderiv ℝ (fun Y => α Y U) X V

def IsConstantTwoForm (n : ℕ) (ω : TwoForm n) : Prop :=
  ∀ X Y : MatrixSpace n, ω X = ω Y

def PoissonCommute (n : ℕ) (ω : TwoForm n) (f g : MatrixSpace n → ℝ) : Prop :=
  ∀ X U V : MatrixSpace n,
    (∀ W : MatrixSpace n, ω X U W = fderiv ℝ f X W) →
    (∀ W : MatrixSpace n, ω X V W = fderiv ℝ g X W) →
    ω X U V = 0

def PoissonCommuteOn (n : ℕ) (ω : TwoForm n) (f g : MatrixSpace n → ℝ)
    (S : Set (MatrixSpace n)) : Prop :=
  ∀ X ∈ S, ∀ U V : MatrixSpace n,
    (∀ W : MatrixSpace n, ω X U W = fderiv ℝ f X W) →
    (∀ W : MatrixSpace n, ω X V W = fderiv ℝ g X W) →
    ω X U V = 0

def IsCompletelyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∃ i₀, f i₀ = H) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

def IsPolynomialFunction (n : ℕ) (f : MatrixSpace n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℝ,
    ∀ X : MatrixSpace n, f X = MvPolynomial.eval (fun ij => X ij.1 ij.2) P

def IsPolynomiallyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, IsPolynomialFunction n (f i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∃ i₀, f i₀ = H) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      IsOpen {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)} ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

def IsC1CompletelyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, ContDiff ℝ 1 (f i)) ∧
      (∀ i, PoissonCommute n ω H (f i)) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

def stdSympJ (n : ℕ) : MatrixSpace n :=
  Matrix.of fun i j =>
    if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then 1
    else if i.1 % 2 = 1 ∧ i.1 = j.1 + 1 then -1
    else 0

def factorizedTwoForm (n : ℕ) (B Ω : MatrixSpace n) : TwoForm n :=
  fun _ =>
    { toFun := fun U =>
        { toFun := fun V => (B * U * Ω * V.transpose).trace
          map_add' := fun V₁ V₂ =>
            (congrArg Matrix.trace
              ((congrArg (B * U * Ω * ·) (Matrix.transpose_add V₁ V₂)).trans
                (mul_add (B * U * Ω) V₁.transpose V₂.transpose))).trans
              (Matrix.trace_add _ _)
          map_smul' := fun c V =>
            (congrArg Matrix.trace
              ((congrArg (B * U * Ω * ·) (Matrix.transpose_smul c V)).trans
                (Matrix.mul_smul (B * U * Ω) c V.transpose))).trans
              (Matrix.trace_smul c _) }
      map_add' := fun U₁ U₂ => LinearMap.ext fun V =>
        (congrArg Matrix.trace
          ((congrArg (· * V.transpose)
            ((congrArg (· * Ω) (mul_add B U₁ U₂)).trans (add_mul _ _ Ω))).trans
            (add_mul _ _ V.transpose))).trans
          (Matrix.trace_add _ _)
      map_smul' := fun c U => LinearMap.ext fun V =>
        (congrArg Matrix.trace
          ((congrArg (· * V.transpose)
            ((congrArg (· * Ω) (Matrix.mul_smul B c U)).trans (Matrix.smul_mul c _ Ω))).trans
            (Matrix.smul_mul c _ V.transpose))).trans
          (Matrix.trace_smul c _) }

def canonicalSympForm (n : ℕ) : TwoForm n :=
  factorizedTwoForm n 1 (stdSympJ n)

def IsHamiltonianTrajectory (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ)
    (γ : ℝ → MatrixSpace n) : Prop :=
  Differentiable ℝ γ ∧ ∀ t : ℝ, ∀ V : MatrixSpace n,
    ω (γ t) (deriv γ t) V = fderiv ℝ H (γ t) V

def pfaffian2 (ω : TwoForm 1) : ℝ :=
  let e00 : MatrixSpace 1 := Matrix.single 0 0 1
  let e01 : MatrixSpace 1 := Matrix.single 0 1 1
  let e10 : MatrixSpace 1 := Matrix.single 1 0 1
  let e11 : MatrixSpace 1 := Matrix.single 1 1 1
  ω 0 e00 e01 * ω 0 e10 e11 - ω 0 e00 e10 * ω 0 e01 e11 + ω 0 e00 e11 * ω 0 e01 e10

def IsLinearHamiltonianGen (ω : TwoForm 1) (H : MatrixSpace 1 → ℝ)
    (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∀ X V : MatrixSpace 1, ω X (L X) V = fderiv ℝ H X V

def IsEllipticElliptic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    L.charpoly = (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 + Polynomial.C (b ^ 2))

def IsHyperbolicHyperbolic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    L.charpoly = (Polynomial.X ^ 2 - Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (b ^ 2))

def IsFocusFocus (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    L.charpoly = ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) *
      ((Polynomial.X + Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2))

def IsEllipticHyperbolic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    L.charpoly = (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (b ^ 2))

theorem howe_dualPair_polynomial_integrability (n : ℕ) (hn : 1 ≤ n) :
    IsSymplecticStructure n (canonicalSympForm n) ∧
      IsExactTwoForm n (canonicalSympForm n) ∧
      IsConstantTwoForm n (canonicalSympForm n) ∧
      IsPolynomiallyIntegrable n (canonicalSympForm n) Matrix.det ∧
      IsCompletelyIntegrable n (canonicalSympForm n) Matrix.det := by
  sorry

theorem factorized_constant_integrability (n : ℕ) (hn : 1 ≤ n)
    (B Ω : MatrixSpace n) (hBs : B.transpose = B) (hBu : IsUnit B.det)
    (hΩs : Ω.transpose = -Ω) (hΩu : IsUnit Ω.det) :
    IsSymplecticStructure n (factorizedTwoForm n B Ω) ∧
      IsExactTwoForm n (factorizedTwoForm n B Ω) ∧
      IsConstantTwoForm n (factorizedTwoForm n B Ω) ∧
      IsPolynomiallyIntegrable n (factorizedTwoForm n B Ω) Matrix.det ∧
      IsCompletelyIntegrable n (factorizedTwoForm n B Ω) Matrix.det := by
  sorry

theorem howe_dualPair_exact_flow :
    (∀ (n : ℕ), 1 ≤ n → ∀ X₀ : MatrixSpace n, IsUnit X₀.det →
      let A : MatrixSpace n := X₀.det • ((X₀.transpose * X₀)⁻¹ * stdSympJ n)
      let γ : ℝ → MatrixSpace n := fun t => X₀ * NormedSpace.exp ((-t) • A)
      IsHamiltonianTrajectory n (canonicalSympForm n) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (∀ t : ℝ, (γ t).det = X₀.det) ∧
        (∀ t : ℝ, (γ t).transpose * γ t = X₀.transpose * X₀) ∧
        (∀ t : ℝ, ((γ t).transpose * γ t).trace = (X₀.transpose * X₀).trace) ∧
        (∀ t : ℝ, γ t * stdSympJ n * (γ t).transpose =
          X₀ * stdSympJ n * X₀.transpose)) ∧
    (∀ X₀ : MatrixSpace 1,
      let γ : ℝ → MatrixSpace 1 :=
        fun t => Real.cos t • X₀ - Real.sin t • ((Matrix.adjugate X₀).transpose * stdSympJ 1)
      IsHamiltonianTrajectory 1 (canonicalSympForm 1) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) ∧
        (X₀ ≠ 0 → ∀ T : ℝ, 0 < T → T < 2 * Real.pi → γ T ≠ X₀)) ∧
    (∀ X₀ : MatrixSpace 1,
      let B : MatrixSpace 1 := Matrix.diagonal ![1, -1]
      let γ : ℝ → MatrixSpace 1 :=
        fun t => Real.cosh t • X₀ - Real.sinh t • (B * (Matrix.adjugate X₀).transpose * stdSympJ 1)
      IsHamiltonianTrajectory 1 (factorizedTwoForm 1 B (stdSympJ 1)) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (X₀ ≠ 0 → ∀ R : ℝ, ∃ t : ℝ, R < ((γ t).transpose * γ t).trace)) := by
  sorry

theorem twoByTwo_constant_rigidity_and_trichotomy :
    (∀ ω : TwoForm 1, IsSymplecticStructure 1 ω → IsConstantTwoForm 1 ω →
      pfaffian2 ω ≠ 0 ∧
        (∃! L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1, IsLinearHamiltonianGen ω Matrix.det L) ∧
        (∀ L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1, IsLinearHamiltonianGen ω Matrix.det L →
          LinearMap.det L = (pfaffian2 ω ^ 2)⁻¹ ∧
            L.charpoly = Polynomial.X ^ 4 -
              Polynomial.C ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) *
                Polynomial.X ^ 2 +
              Polynomial.C ((pfaffian2 ω ^ 2)⁻¹) ∧
            L ^ 4 - ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) • L ^ 2 +
              (pfaffian2 ω ^ 2)⁻¹ • (1 : Module.End ℝ (MatrixSpace 1)) = 0 ∧
            (IsEllipticElliptic L ∨ IsHyperbolicHyperbolic L ∨ IsFocusFocus L) ∧
            ¬ (IsEllipticElliptic L ∧ IsHyperbolicHyperbolic L) ∧
            ¬ (IsEllipticElliptic L ∧ IsFocusFocus L) ∧
            ¬ (IsHyperbolicHyperbolic L ∧ IsFocusFocus L) ∧
            ¬ IsEllipticHyperbolic L) ∧
        (∃ F : MatrixSpace 1 → ℝ,
          IsPolynomialFunction 1 F ∧
            ContDiff ℝ (⊤ : ℕ∞) F ∧
            (∀ (c : ℝ) (X : MatrixSpace 1), F (c • X) = c ^ 2 * F X) ∧
            PoissonCommute 1 ω Matrix.det F ∧
            IsOpen {X : MatrixSpace 1 |
              LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]} ∧
            Dense {X : MatrixSpace 1 |
              LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]}) ∧
        IsPolynomiallyIntegrable 1 ω Matrix.det ∧
        IsCompletelyIntegrable 1 ω Matrix.det) ∧
    (∃ ω_ee ω_hh ω_ff : TwoForm 1,
      (IsSymplecticStructure 1 ω_ee ∧ IsConstantTwoForm 1 ω_ee ∧
        ∃ L, IsLinearHamiltonianGen ω_ee Matrix.det L ∧ IsEllipticElliptic L) ∧
      (IsSymplecticStructure 1 ω_hh ∧ IsConstantTwoForm 1 ω_hh ∧
        ∃ L, IsLinearHamiltonianGen ω_hh Matrix.det L ∧ IsHyperbolicHyperbolic L) ∧
      (IsSymplecticStructure 1 ω_ff ∧ IsConstantTwoForm 1 ω_ff ∧
        ∃ L, IsLinearHamiltonianGen ω_ff Matrix.det L ∧ IsFocusFocus L)) := by
  sorry

theorem exists_smooth_nonintegrable_symplectic (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ω₂ : TwoForm n) (𝒰 𝒱 : Set (MatrixSpace n)),
      IsSymplecticStructure n ω₂ ∧
        IsExactTwoForm n ω₂ ∧
        IsOpen 𝒰 ∧ IsOpen 𝒱 ∧ 𝒱.Nonempty ∧ 𝒱 ⊆ 𝒰 ∧ (∀ X ∈ 𝒰, 0 < X.det) ∧
        (∀ (k : ℕ) (f : Fin k → MatrixSpace n → ℝ),
          (∀ i, ContDiff ℝ 1 (f i)) →
          (∀ i, PoissonCommuteOn n ω₂ Matrix.det (f i) 𝒰) →
          (∀ i j, PoissonCommuteOn n ω₂ (f i) (f j) 𝒰) →
          ∀ X ∈ 𝒱,
            Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => fderiv ℝ (f i) X)) ≤
              2 * n ^ 2 - 1) ∧
        ¬ IsC1CompletelyIntegrable n ω₂ Matrix.det ∧
        ¬ IsCompletelyIntegrable n ω₂ Matrix.det ∧
        (n = 1 → ∃ K : Set (MatrixSpace n),
          IsCompact K ∧ (∀ X ∈ K, 0 < X.det) ∧
            ∀ X, X ∉ K → ω₂ X = canonicalSympForm n X) := by
  sorry

theorem mathoverflow_306032 :
    ∀ n : ℕ, 1 ≤ n →
      ∃ ω₁ ω₂ : TwoForm n,
        IsSymplecticStructure n ω₁ ∧
          IsSymplecticStructure n ω₂ ∧
          IsCompletelyIntegrable n ω₁ Matrix.det ∧
          ¬ IsCompletelyIntegrable n ω₂ Matrix.det := by
  sorry

end Mathoverflow306032

end
