import Mathlib

open Matrix Complex

/-- Pauli matrices `σ_x, σ_y, σ_z` in the computational basis `|0⟩,|1⟩`
(source: "σ=(σ_x,σ_y,σ_z) for the Pauli matrices"). -/
noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -I; I, 0]
  | 2 => !![1, 0; 0, -1]

/-- `n·σ` for a real vector `n ∈ ℝ³`. -/
noncomputable def dotSigma (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, ((n k : ℝ) : ℂ) • pauli k

/-- A real orthonormal frame `(e_1,e_2,e_3)` of `ℝ³` (source: "real orthonormal frames"). -/
def IsOrthonormalFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0

/-- Source: `A_0 = 1`, `A_i = e_i·σ` (index `μ ∈ {0,1,2,3}`; `μ = i+1` uses `e_{i+1}`). -/
noncomputable def frameObs (e : Fin 3 → Fin 3 → ℝ) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : μ = 0 then 1 else dotSigma (e (μ.pred h))

/-- Three-qubit basis index, tensor order `((central, outer), central)`. -/
abbrev Q3 := (Fin 2 × Fin 2) × Fin 2

/-- Source Eq. (tau): `(τ_{μν})_k = Tr(ρ A_μ ⊗ σ_k ⊗ C_ν)` with `C_ν` built from frame `f`. -/
noncomputable def tau (ρ : Matrix Q3 Q3 ℂ) (e f : Fin 3 → Fin 3 → ℝ) (μ ν : Fin 4) :
    Fin 3 → ℝ :=
  fun k => (trace (ρ * kronecker (kronecker (frameObs e μ) (pauli k)) (frameObs f ν))).re

/-- `|W⟩ = (|001⟩+|010⟩+|100⟩)/√3`. -/
noncomputable def wVec : Q3 → ℂ :=
  fun p => if (p.1.1 : ℕ) + (p.1.2 : ℕ) + (p.2 : ℕ) = 1 then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0

/-- `ρ_W = |W⟩⟨W|`. -/
noncomputable def rhoW : Matrix Q3 Q3 ℂ := vecMulVec wVec (star wVec)

/-- Corollary 2: `ρ_v = v ρ_W + (1-v) 𝟙/8`. -/
noncomputable def rhoV (v : ℝ) : Matrix Q3 Q3 ℂ :=
  ((v : ℝ) : ℂ) • rhoW + (((1 - v) / 8 : ℝ) : ℂ) • (1 : Matrix Q3 Q3 ℂ)

/-- Charlie ignored (source proof of Corollary 3: "restricts both pairs to `ν=ν'=0`"):
values `(τ_{μ0}·n)^2 + (τ_{μ'0}·n')^2`; its maximum is `N_A(ρ)^2`. -/
def nASqSet (ρ : Matrix Q3 Q3 ℂ) : Set ℝ :=
  {x | ∃ e f : Fin 3 → Fin 3 → ℝ, IsOrthonormalFrame e ∧ IsOrthonormalFrame f ∧
    ∃ μ μ' : Fin 4, ∃ n n' : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧ n' ⬝ᵥ n' = 1 ∧ n ⬝ᵥ n' = 0 ∧
      x = (tau ρ e f μ 0 ⬝ᵥ n) ^ 2 + (tau ρ e f μ' 0 ⬝ᵥ n') ^ 2}

/-- Alice ignored: `μ=μ'=0`; its maximum is `N_C(ρ)^2`. -/
def nCSqSet (ρ : Matrix Q3 Q3 ℂ) : Set ℝ :=
  {x | ∃ e f : Fin 3 → Fin 3 → ℝ, IsOrthonormalFrame e ∧ IsOrthonormalFrame f ∧
    ∃ ν ν' : Fin 4, ∃ n n' : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧ n' ⬝ᵥ n' = 1 ∧ n ⬝ᵥ n' = 0 ∧
      x = (tau ρ e f 0 ν ⬝ᵥ n) ^ 2 + (tau ρ e f 0 ν' ⬝ᵥ n') ^ 2}

/-- Corollary 3: `N_A(W) = N_C(W) = 2√2/3 < 1`, and for `ρ_v` (`0 ≤ v ≤ 1`) the value is
`2√2 v/3` (squared maxima `8v²/9`, attained). -/
def wishpool_target_prop : Prop :=
  (IsGreatest (nASqSet rhoW) (8 / 9) ∧ IsGreatest (nCSqSet rhoW) (8 / 9) ∧
    Real.sqrt (sSup (nASqSet rhoW)) = 2 * Real.sqrt 2 / 3 ∧
    Real.sqrt (sSup (nCSqSet rhoW)) = 2 * Real.sqrt 2 / 3 ∧
    2 * Real.sqrt 2 / 3 < 1) ∧
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    IsGreatest (nASqSet (rhoV v)) (v ^ 2 * (8 / 9)) ∧
    IsGreatest (nCSqSet (rhoV v)) (v ^ 2 * (8 / 9)) ∧
    Real.sqrt (sSup (nASqSet (rhoV v))) = 2 * Real.sqrt 2 * v / 3 ∧
    Real.sqrt (sSup (nCSqSet (rhoV v))) = 2 * Real.sqrt 2 * v / 3
