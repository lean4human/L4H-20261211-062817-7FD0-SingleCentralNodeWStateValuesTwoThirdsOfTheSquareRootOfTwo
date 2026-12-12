import Target

open Matrix Complex
open scoped Kronecker

private theorem W.tracePauli (k : Fin 3) : (pauli k).trace = 0 := by
  fin_cases k <;> norm_num [pauli, Matrix.trace, Fin.sum_univ_two]

private noncomputable def W.response (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![ ((A 0 1).re + (A 1 0).re) / 3,
     ((A 1 0).im - (A 0 1).im) / 3,
     (A 1 1).re / 3 ]

private theorem W.pureLeft (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) :
    (trace (rhoW * ((A ⊗ₖ pauli k) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))).re =
      W.response A k := by
  have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 3 : ℝ) ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  rw [rhoW, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  fin_cases k <;>
    norm_num [dotProduct, Matrix.vecMul, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, wVec, pauli, W.response, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
      div_eq_mul_inv, ← mul_pow] <;>
    field_simp [hn]
  all_goals rw [hs]
  all_goals ring

private theorem W.pureRight (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) :
    (trace (rhoW * (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli k) ⊗ₖ A))).re =
      W.response A k := by
  have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 3 : ℝ) ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  rw [rhoW, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  fin_cases k <;>
    norm_num [dotProduct, Matrix.vecMul, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, wVec, pauli, W.response, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
      div_eq_mul_inv, ← mul_pow] <;>
    field_simp [hn]
  all_goals rw [hs]
  all_goals ring

private theorem W.response_one :
    W.response (1 : Matrix (Fin 2) (Fin 2) ℂ) = ![0, 0, 1 / 3] := by
  funext k
  fin_cases k <;> norm_num [W.response, Matrix.one_apply]

private theorem W.response_dotSigma (u : Fin 3 → ℝ) :
    W.response (dotSigma u) = ![2 * u 0 / 3, 2 * u 1 / 3, -u 2 / 3] := by
  funext k
  fin_cases k <;>
    norm_num [W.response, dotSigma, Fin.sum_univ_succ, pauli, Matrix.add_apply,
      Matrix.smul_apply, Matrix.zero_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, smul_eq_mul] <;>
    ring

private theorem W.frame_sq (e : Fin 3 → Fin 3 → ℝ) (he : IsOrthonormalFrame e)
    (μ : Fin 4) :
    ∑ k, (W.response (frameObs e μ) k) ^ 2 ≤ 4 / 9 := by
  by_cases h : μ = 0
  · subst μ
    norm_num [frameObs, W.response_one, Fin.sum_univ_succ]
  · rw [frameObs, dite_eq_right h, W.response_dotSigma]
    have hu := he (μ.pred h) (μ.pred h)
    simp [dotProduct, Fin.sum_univ_succ] at hu
    simp [Fin.sum_univ_succ]
    nlinarith [sq_nonneg (e (μ.pred h) 2)]

private theorem W.withNoise {M : Matrix Q3 Q3 ℂ} (v : ℝ) (hM : M.trace = 0) :
    (trace (rhoV v * M)).re = v * (trace (rhoW * M)).re := by
  rw [rhoV, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_add,
    trace_smul, trace_smul, hM]
  simp [smul_eq_mul, Complex.mul_re]

private theorem W.tauLeft (v : ℝ) (e f : Fin 3 → Fin 3 → ℝ) (μ : Fin 4) (k : Fin 3) :
    tau (rhoV v) e f μ 0 k = v * W.response (frameObs e μ) k := by
  simp only [tau, show frameObs f 0 = 1 by simp [frameObs]]
  rw [W.withNoise v]
  · simp only [Matrix.kronecker, W.pureLeft]
  · simp [Matrix.trace_kronecker, W.tracePauli]

private theorem W.tauRight (v : ℝ) (e f : Fin 3 → Fin 3 → ℝ) (ν : Fin 4) (k : Fin 3) :
    tau (rhoV v) e f 0 ν k = v * W.response (frameObs f ν) k := by
  simp only [tau, show frameObs e 0 = 1 by simp [frameObs]]
  rw [W.withNoise v]
  · simp only [Matrix.kronecker, W.pureRight]
  · simp [Matrix.trace_kronecker, W.tracePauli]

private theorem W.dot_sq (v : ℝ) (e : Fin 3 → Fin 3 → ℝ) (he : IsOrthonormalFrame e)
    (μ : Fin 4) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    ((fun k => v * W.response (frameObs e μ) k) ⬝ᵥ n) ^ 2 ≤ v ^ 2 * (4 / 9) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => v * W.response (frameObs e μ) k) n
  have hn' : ∑ k, n k ^ 2 = 1 := by simpa only [pow_two, dotProduct] using hn
  rw [hn', mul_one] at hCS
  simp_rw [mul_pow] at hCS
  rw [← Finset.mul_sum] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left (W.frame_sq e he μ) (sq_nonneg v))

private def W.axes (i j : Fin 3) : ℝ := if i = j then 1 else 0

private theorem W.axes_orthonormal : IsOrthonormalFrame W.axes := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [W.axes, dotProduct, Fin.sum_univ_succ]

private theorem W.greatestLeft (v : ℝ) :
    IsGreatest (nASqSet (rhoV v)) (v ^ 2 * (8 / 9)) := by
  have h0 := W.axes_orthonormal 0 0
  have h1 := W.axes_orthonormal 1 1
  have h01 := W.axes_orthonormal 0 1
  norm_num at h0 h1 h01
  constructor
  · refine ⟨W.axes, W.axes, W.axes_orthonormal, W.axes_orthonormal,
      1, 2, W.axes 0, W.axes 1, h0, h1, h01, ?_⟩
    simp_rw [dotProduct, W.tauLeft]
    have hframe1 : frameObs W.axes 1 = dotSigma (W.axes 0) := by
      simp [frameObs]
    have hframe2 : frameObs W.axes 2 = dotSigma (W.axes 1) := by
      simp [frameObs]
    norm_num [hframe1, hframe2, W.response_dotSigma, W.axes, Fin.sum_univ_succ]
    ring
  · rintro x ⟨e, f, he, _, μ, μ', n, n', hn, hn', _, rfl⟩
    have hμ := W.dot_sq v e he μ n hn
    have hμ' := W.dot_sq v e he μ' n' hn'
    rw [show tau (rhoV v) e f μ 0 = _ from funext (W.tauLeft v e f μ),
      show tau (rhoV v) e f μ' 0 = _ from funext (W.tauLeft v e f μ')]
    linarith

private theorem W.right_eq_left (v : ℝ) : nCSqSet (rhoV v) = nASqSet (rhoV v) := by
  have hswap (e f : Fin 3 → Fin 3 → ℝ) (i : Fin 4) :
      tau (rhoV v) e f 0 i = tau (rhoV v) f e i 0 := by
    funext k
    rw [W.tauRight, W.tauLeft]
  ext x
  constructor
  · rintro ⟨e, f, he, hf, ν, ν', n, n', hn, hn', hnorth, hx⟩
    exact ⟨f, e, hf, he, ν, ν', n, n', hn, hn', hnorth, by rwa [hswap, hswap] at hx⟩
  · rintro ⟨e, f, he, hf, μ, μ', n, n', hn, hn', hnorth, hx⟩
    exact ⟨f, e, hf, he, μ, μ', n, n', hn, hn', hnorth, by rwa [hswap, hswap]⟩

private theorem W.sqrt_value (v : ℝ) (hv : 0 ≤ v) :
    Real.sqrt (v ^ 2 * (8 / 9)) = 2 * Real.sqrt 2 * v / 3 := by
  have hbase : Real.sqrt (8 / 9 : ℝ) = 2 * Real.sqrt 2 / 3 := by
    have h : (8 / 9 : ℝ) = (2 / 3) ^ 2 * 2 := by norm_num
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv, hbase]
  ring

private theorem W.noisy (v : ℝ) (hv : 0 ≤ v) :
    IsGreatest (nASqSet (rhoV v)) (v ^ 2 * (8 / 9)) ∧
    IsGreatest (nCSqSet (rhoV v)) (v ^ 2 * (8 / 9)) ∧
    Real.sqrt (sSup (nASqSet (rhoV v))) = 2 * Real.sqrt 2 * v / 3 ∧
    Real.sqrt (sSup (nCSqSet (rhoV v))) = 2 * Real.sqrt 2 * v / 3 := by
  have ha := W.greatestLeft v
  rw [W.right_eq_left]
  refine ⟨ha, ha, ?_, ?_⟩ <;> rw [ha.csSup_eq, W.sqrt_value v hv]

theorem wishpool_solution : wishpool_target_prop := by
  have hpure := W.noisy 1 (by norm_num)
  have hρ : rhoV 1 = rhoW := by simp [rhoV]
  rw [hρ] at hpure
  norm_num at hpure
  obtain ⟨ha, hc, hsa, hsc⟩ := hpure
  refine ⟨⟨ha, hc, hsa, hsc, ?_⟩, fun v hv _ => W.noisy v hv⟩
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]
