/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import HabermanTataruC1Calderon3D

/-!
# Solution: Haberman–Tataru (2013) Global 3D `C¹` Calderón Uniqueness from Weak `H¹(Q_L)` DtN Data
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

section Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
            exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩
            exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩
    exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩
    exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      exact ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e
          (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩,
        (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨_, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]
    exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakIsoHarmonic_iff {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ) (U : H1Ambient L) :
    IsWeakH1IsoHarmonic L γ U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L (isoMat3 γ) ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => ?_⟩
    exact hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma hasEqualWeakH1IsoDtN_toExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN hL hc_min
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂) := by
  intro g h hg hh
  let hA₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁_cont
  let hA₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂_cont
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
  have hU₁ : IsWeakH1IsoHarmonic L γ₁ U₁.1 :=
    (isWeakIsoHarmonic_iff hL γ₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩
  have hU₂ : IsWeakH1IsoHarmonic L γ₂ U₂.1 :=
    (isWeakIsoHarmonic_iff hL γ₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

end Bridge

theorem exists_unique_weakIsoDirichletLift {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    ∀ G ∈ H1Box3 L, ∃! U : H1Ambient L, IsWeakH1IsoHarmonic L γ U ∧ U - G ∈ H10Box3 L := by
  intro G hG
  let hA := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ_cont
  let hE := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd
  let g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨G, (mem_H1Box3_iff L G).mp hG⟩
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA hE g
  refine ⟨u.1, ⟨(isWeakIsoHarmonic_iff hL γ u.1).mpr ⟨u.2,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA hE g⟩,
    (mem_H10Box3_iff hL _).mpr ⟨(u - g).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA hE g⟩⟩, ?_⟩
  rintro V ⟨hV_harm, hV_sub⟩
  obtain ⟨hV_mem, hV_h⟩ := (isWeakIsoHarmonic_iff hL γ V).mp hV_harm
  obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
  exact congrArg Subtype.val
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA hE hV_0 hV_h)

theorem embH1_mem_H10Box3_of_C1_compact_support {R L : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) :
    ∀ G : H1Ambient L, IsH1Jet L g G → G ∈ H10Box3 L := by
  intro G hG
  have hG_eq := eq_embH1_of_isH1Jet hL hg hG
  rw [hG_eq]
  exact (mem_H10Box3_iff hL _).mpr
    ⟨(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g hg).2,
     MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.embH1_mem_H10Box3_of_C1_compact_support
       hL hR hRL hg hsupp⟩

theorem haberman_tataru_c1_calderon_3D_H1 {R L c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsoDtN L γ₁ γ₂) :
    γ₁ = γ₂ :=
  MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_c1_calderon_3D_H1
    hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    (hasEqualWeakH1IsoDtN_toExt hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ hdtn)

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
  obtain ⟨γ, hγ, hsupp, hbnd, hnot_hol⟩ :=
    MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_c1_strict_separation_witness_3D
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨γ, hγ, hsupp, hbnd, hnot_hol, ?_, ?_⟩
  · intro g h hg _ G _ U₁ U₂ hG _ hU₁ hsub₁ hU₂ hsub₂
    have hG_eq := eq_embH1_of_isH1Jet h3 (hg.of_le (by norm_num)) hG
    have hG_mem : G ∈ H1Box3 3 := by
      rw [hG_eq]
      exact (mem_H1Box3_iff 3 _).mpr
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 3 h3 g (hg.of_le (by norm_num))).2
    obtain ⟨_, _, huniq⟩ := exists_unique_weakIsoDirichletLift h3 hhalf hγ.continuous hbnd G hG_mem
    have h12 : U₁ = U₂ := (huniq U₁ ⟨hU₁, hsub₁⟩).trans (huniq U₂ ⟨hU₂, hsub₂⟩).symm
    rw [h12]
  · let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 3 h3
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.cornerSqTrace 3)
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.contDiff_cornerSqTrace 3).of_le (by simp))
    refine ⟨G.1, isH1Jet_embH1 h3
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.contDiff_cornerSqTrace 3).of_le (by simp)), ?_⟩
    exact exists_unique_weakIsoDirichletLift h3 hhalf hγ.continuous hbnd G.1 ((mem_H1Box3_iff 3 _).mpr G.2)

end HabermanTataruC1Calderon3DChallenge
end
