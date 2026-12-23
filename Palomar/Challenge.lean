/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Haberman–Tataru (2013) Global 3D `C¹` Calderón Uniqueness from Weak `H¹(Q_L)` DtN Data

Four self-contained Mathlib-only theorems formalizing **Haberman–Tataru (2013, Duke Math. J.)
Theorem 1.1** — global 3D `C¹` Calderón uniqueness directly from the non-vacuous Hilbert Sobolev
weak `H¹(Q_L)` conormal Dirichlet-to-Neumann (DtN) map, breaking the `C^{3/2}` barrier with
**zero** second derivatives, **zero** Hölder gradient modulus `α > 0`, **zero** smallness
restriction, and **zero** globally `C²` Dirichlet solver assumptions:

1. `exists_unique_weakIsoDirichletLift`: unconditional Lax–Milgram weak `H¹(Q_L)` Dirichlet
   solvability for every continuous uniformly elliptic conductivity `0 < c_min ≤ γ ≤ C_max` and
   every trace `G ∈ H¹(Q_L)`.
2. `embH1_mem_H10Box3_of_C1_compact_support`: every compactly supported `C¹` function inside
   `ball 0 R` (`2R < L`) has its `H¹(Q_L)` jet in `H¹₀(Q_L)` (enabling exact zero-mollification
   `C¹` weak Alessandrini testing).
3. `haberman_tataru_c1_calderon_3D_H1`: global 3D `C¹` Calderón uniqueness (`γ₁ = γ₂`) directly
   from `HasEqualWeakH1IsoDtN L γ₁ γ₂`, proved via Bourgain `X_{ζ,τ}^{1/2}` averaged symbol energy
   estimates, simultaneous Markov pigeonhole, zero-mollification `C¹` CGO quasimodes, and the exact
   `C¹` weak Alessandrini identity.
4. `haberman_tataru_c1_strict_separation_witness_3D`: explicit compactly supported elliptic
   conductivity `γ ∈ C¹ \ ⋃_{α > 0} C^{1,α}` (`1/2 ≤ γ ≤ 3/2`, non-Hölder gradient for every
   `α > 0`) satisfying `HasEqualWeakH1IsoDtN 3 γ γ` and admitting a unique weak `H¹(Q_3)` Dirichlet
   solution on the corner trace `cornerSqTrace 3`, formally proving strict separation beyond every
   `C^{1,α}` theorem.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace HabermanTataruC1Calderon3DChallenge
open MeasureTheory Metric Set Matrix _root_.InnerProductSpace
open scoped RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- `U ∈ L²(Q_L; ℝ⁴)` represents the `H¹(Q_L)` jet `(u, ∇u)` of `u : R3 → ℝ`. -/
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

/-- Hilbert Sobolev space `H¹(Q_L)` defined via distributional integration by parts against all
`C²` test functions vanishing on `∂Q_L`. -/
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the `H¹`-norm closure of `C²` functions vanishing on `∂Q_L`. -/
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

/-- Weak anisotropic energy bilinear form `∫_{Q_L} (∇U)ᵀ A (∇V) dx` on `H¹(Q_L)`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- `U ∈ H¹(Q_L)` is weakly `γ`-harmonic: `∀ E ∈ H¹₀(Q_L), ∫_{Q_L} γ(x) ∇U · ∇E dx = 0`. -/
def IsWeakH1IsoHarmonic (L : ℝ) (γ : R3 → ℝ) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L (isoMat3 γ) U E = 0

/-- **Non-vacuous weak conormal `H¹(Q_L)` DtN equality (`Λ_{γ₁} = Λ_{γ₂}`):**
for every `C²` boundary traces `g, h` with `H¹(Q_L)` jets `G, H`, the unique weak `γ₁`- and
`γ₂`-harmonic `H¹(Q_L)` Dirichlet lifts `U₁, U₂ ∈ G + H¹₀(Q_L)` satisfy
`∫_{Q_L} γ₁ ∇U₁ · ∇H dx = ∫_{Q_L} γ₂ ∇U₂ · ∇H dx`. -/
def HasEqualWeakH1IsoDtN (L : ℝ) (γ₁ γ₂ : R3 → ℝ) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1IsoHarmonic L γ₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1IsoHarmonic L γ₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L (isoMat3 γ₁) U₁ H = h1AnisoBilin L (isoMat3 γ₂) U₂ H

/-- Corner squared-distance trace `x ↦ ‖x - (L/2, L/2, L/2)‖²` on `Q_L`. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

/-- **Unconditional `H¹(Q_L)` Weak Dirichlet Solvability (Non-Vacuity of Weak DtN):**
for every `L > 0` and every continuous uniformly elliptic isotropic conductivity
`0 < c_min ≤ γ(x) ≤ C_max`, every `G ∈ H¹(Q_L)` admits a unique weak `γ`-harmonic Dirichlet lift
`U ∈ G + H¹₀(Q_L)`. -/
theorem exists_unique_weakIsoDirichletLift {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1IsoHarmonic L γ U ∧ U - G ∈ H10Box3 L := by
  sorry

/-- **Compactly Supported `C¹` Functions Embed into `H¹₀(Q_L)`:**
for `0 ≤ R` with `2R < L`, every `C¹` function `g` vanishing for `‖x‖ > R` has its `H¹(Q_L)` jet
in `H¹₀(Q_L)`. -/
theorem embH1_mem_H10Box3_of_C1_compact_support {R L : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) :
    ∀ G : H1Ambient L, IsH1Jet L g G → G ∈ H10Box3 L := by
  sorry

/-- **Haberman–Tataru (2013) Theorem 1.1 — Global 3D `C¹` Calderón Uniqueness from Weak `H¹` DtN:**
for arbitrary `C¹` uniformly elliptic conductivities `γ₁, γ₂` equal to `1` outside `closedBall 0 R`
(`2R < L`) — with **zero** second derivatives, **zero** Hölder gradient modulus `α > 0`, and
**zero** smallness restriction — equal weak `H¹(Q_L)` conormal DtN pairings imply `γ₁ = γ₂`. -/
theorem haberman_tataru_c1_calderon_3D_H1 {R L c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    γ₁ = γ₂ := by
  sorry

/-- **Strict Separation Witness (`C¹ \ ⋃_{α > 0} C^{1,α}`) & Non-Vacuity:**
there exists a compactly supported `C¹` elliptic conductivity `γ` (`1/2 ≤ γ ≤ 3/2`,
`tsupport (γ - 1) ⊆ closedBall 0 1`) whose Fréchet derivative fails to be `α`-Hölder for EVERY
`α > 0`, satisfying `HasEqualWeakH1IsoDtN 3 γ γ` and admitting a unique weak `γ`-harmonic
`H¹(Q_3)` Dirichlet solution on the corner trace `cornerSqTrace 3`. -/
theorem haberman_tataru_c1_strict_separation_witness_3D :
    ∃ γ : R3 → ℝ,
      ContDiff ℝ 1 γ ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      (∀ x : R3, (1 / 2 : ℝ) ≤ γ x ∧ γ x ≤ 3 / 2) ∧
      (∀ α : ℝ, 0 < α →
        ¬∃ L₁ : ℝ, ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) ∧
      HasEqualWeakH1IsoDtN 3 γ γ ∧
      ∃ G : H1Ambient 3, IsH1Jet 3 (cornerSqTrace 3) G ∧
        ∃! U : H1Ambient 3, IsWeakH1IsoHarmonic 3 γ U ∧ U - G ∈ H10Box3 3 := by
  sorry

end HabermanTataruC1Calderon3DChallenge
end
