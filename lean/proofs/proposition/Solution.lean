-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaEGFMachinery

open PowerSeries
open D5.S1.Recurrence.Residue.IntegralEGFComposition
open D5.S1.Recurrence.Residue.HannaEGFMachinery

/-- Representatives modulo 8 of the terms at indices 0 through 17. -/
private def residues : List ℤ :=
  [1, 1, 1, -1, 2, -2, 0, 2, 2, 2, 0, 0, -4, -4, 0, 0, -4, -4]

private def ordinaryCoeffs (a : List ℤ) : List ℚ :=
  a.zipIdx.map fun (z, n) => (z : ℚ) / n.factorial

private noncomputable def series (a : List ℚ) : PowerSeries ℚ :=
  Polynomial.ofCoeffList a

private theorem series_coeff (a : List ℚ) (n : ℕ) :
    coeff n (series a) = a[n]?.getD 0 := by
  simp [series, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD]

private theorem ordinaryCoeff (a : List ℤ) (n : ℕ) :
    (ordinaryCoeffs a)[n]?.getD 0 = (a[n]?.getD 0 : ℚ) / n.factorial := by
  by_cases hn : n < a.length
  · simp [ordinaryCoeffs, List.getElem?_eq_getElem hn]
  · have hlen : (ordinaryCoeffs a).length ≤ n := by
      simpa [ordinaryCoeffs] using Nat.le_of_not_lt hn
    simp [List.getElem?_eq_none hlen, List.getElem?_eq_none (Nat.le_of_not_lt hn)]

private theorem eCoeff_series (a : List ℤ) (n : ℕ) :
    eCoeff (series (ordinaryCoeffs a)) n = (a[n]?.getD 0 : ℚ) := by
  rw [eCoeff, series_coeff, ordinaryCoeff]
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private noncomputable def F := series (ordinaryCoeffs residues)
private noncomputable def B := series (ordinaryCoeffs residues.tail)

private theorem derivative_F : derivative (R := ℚ) F = B := by
  ext n
  simp only [F, B, coeff_derivative, series_coeff, ordinaryCoeff,
    List.getElem?_tail, Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private theorem B_constant : constantCoeff B = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, series_coeff, ordinaryCoeff]
  norm_num [residues]

private def addCoeffs (a b : List ℚ) : List ℚ :=
  List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b

private def mulCoeffs : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, b => addCoeffs (b.map (a * ·)) (0 :: mulCoeffs as b)

private theorem series_add (a b : List ℚ) :
    series (addCoeffs a b) = series a + series b := by
  simp [series, addCoeffs, Polynomial.ofCoeffList_zipWithAll_add]

private theorem series_scale (c : ℚ) (a : List ℚ) :
    series (a.map (c * ·)) = C c * series a := by
  simp [series, Polynomial.ofCoeffList_map_mul]

private theorem series_X_mul (a : List ℚ) :
    series (0 :: a) = X * series a := by
  simp [series, Polynomial.ofCoeffList_zero_cons]

private theorem series_cons (c : ℚ) (a : List ℚ) :
    series (c :: a) = C c + X * series a := by
  simp [series, Polynomial.ofCoeffList_cons]

private theorem series_mul (a b : List ℚ) :
    series (mulCoeffs a b) = series a * series b := by
  induction a with
  | nil => simp [mulCoeffs, series]
  | cons c a ih =>
    simp [mulCoeffs, series_add, series_scale, series_cons, ih, add_mul,
      mul_assoc]

/-- The coefficient lists for the clearing power and the cleared substitution. -/
private def clearDenominator (b : List ℚ) : List ℚ → List ℚ × List ℚ
  | [] => ([1], [])
  | c :: cs =>
    let (power, numerator) := clearDenominator b cs
    let nextPower := mulCoeffs b power
    (nextPower, addCoeffs (nextPower.map (c * ·)) (0 :: numerator))

private theorem clearDenominator_spec (b a : List ℚ)
    (hb : constantCoeff (series b) = 1) :
    series (clearDenominator b a).1 = series b ^ a.length ∧
    series (clearDenominator b a).2 =
      series b ^ a.length * (series a).subst (X * (series b)⁻¹) := by
  have hs : HasSubst (X * (series b)⁻¹) := PowerSeries.HasSubst.X'.mul_left
  have hinv : series b * (series b)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hb])
  have hcancel : series b * (X * (series b)⁻¹) = X := by
    rw [mul_left_comm, hinv, mul_one]
  induction a with
  | nil =>
    have hzero : subst (X * (series b)⁻¹) (0 : PowerSeries ℚ) = 0 :=
      by rw [← coe_substAlgHom hs, map_zero]
    have hnil : series [] = 0 := by simp [series]
    simp [clearDenominator, hnil, hzero, series_cons]
  | cons c cs ih =>
    have hp : series b * series (clearDenominator b cs).1 = series b ^ (cs.length + 1) := by
      rw [ih.1, pow_succ']
    have hfactor : series b ^ (cs.length + 1) * (X * (series b)⁻¹) =
        series b ^ cs.length * X := by
      rw [pow_succ, mul_assoc, hcancel]
    constructor
    · simpa only [clearDenominator, series_mul, List.length_cons] using hp
    · simp only [clearDenominator, series_add, series_mul, series_scale, series_X_mul,
        hp, ih.2, List.length_cons]
      rw [series_cons, subst_add hs, subst_mul hs, subst_C, subst_X hs,
        ← PowerSeries.C_apply, mul_add, ← mul_assoc _ (X * (series b)⁻¹), hfactor]
      ring

private def residualCoeffs : List ℚ :=
  let b := ordinaryCoeffs residues.tail
  let (power, numerator) := clearDenominator b (ordinaryCoeffs residues)
  addCoeffs (mulCoeffs b power) (numerator.map (-·))

private theorem residual_eq :
    series residualCoeffs = B ^ (ordinaryCoeffs residues).length *
      (derivative (R := ℚ) F - sourceRhs F 0 1 true) := by
  have h := clearDenominator_spec (ordinaryCoeffs residues.tail) (ordinaryCoeffs residues)
    B_constant
  unfold residualCoeffs
  dsimp only
  rw [series_add, series_mul, h.1]
  have hneg (a : List ℚ) : series (a.map (-·)) = -series a := by
    simp [series, Polynomial.ofCoeffList_map_neg]
  rw [hneg, h.2]
  simp only [sourceRhs, ite_true, pow_one, derivative_F]
  change B * B ^ _ + -(B ^ _ * F.subst (X * B⁻¹)) = _
  ring

private def divisibleByEight (entry : ℚ × ℕ) : Bool :=
  (entry.1 * (entry.2.factorial : ℚ) / 8).den == 1

/-- Every entry of the cleared residual has factorial-normalized coefficient in 8ℤ. -/
private theorem residual_check : residualCoeffs.zipIdx.all divisibleByEight = true := by
  decide +kernel

private theorem residual_multiple : Multiple 8 (series residualCoeffs) := by
  intro n
  rw [eCoeff, series_coeff]
  cases h : residualCoeffs[n]? with
  | none => exact ⟨0, by simp⟩
  | some c =>
    have hm : (c, n) ∈ residualCoeffs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr h
    have hd := List.all_eq_true.mp residual_check (c, n) hm
    have he : (c * (n.factorial : ℚ) / 8).den = 1 := by
      simpa only [divisibleByEight, beq_iff_eq] using hd
    refine ⟨(c * (n.factorial : ℚ) / 8).num, ?_⟩
    rw [Rat.coe_int_num_of_den_eq_one he]
    simp only [Option.getD_some, Nat.cast_ofNat]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro A h0 hA
  have hF : Integral F := fun n => ⟨residues[n]?.getD 0, eCoeff_series residues n⟩
  have hB : Integral B := derivative_F ▸ integral_derivative hF
  have hR : Multiple 8 (derivative (R := ℚ) F - sourceRhs F 0 1 true) := by
    apply multiple_cancel 8 (U := B ^ (ordinaryCoeffs residues).length)
    · exact integral_pow hB _
    · apply integral_sub (integral_derivative hF)
      simp only [sourceRhs, ite_true, pow_one, derivative_F]
      exact integral_subst hF (integral_X_mul (integral_inv hB B_constant)) (by simp)
    · simp [B_constant]
    · rw [← residual_eq]
      exact residual_multiple
  obtain ⟨a, ha, hdiv⟩ := residual_transfer A F 0 1 8 true h0
    (by simpa only [sourceRhs, ite_true, pow_one] using hA)
    (fun n => residues[n]?.getD 0) (eCoeff_series residues) (by decide)
    (by intro _; rw [derivative_F, B_constant]) hR
  refine ⟨a, ha, fun n hn => ?_⟩
  have hlen : residues.length ≤ n := (show residues.length = 18 by decide) ▸ hn
  simpa [List.getElem?_eq_none hlen] using hdiv n
