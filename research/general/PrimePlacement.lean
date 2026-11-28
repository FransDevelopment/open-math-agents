import DusartAnalytic
import ThetaEventual

namespace PrimePlacement
open Filter

/-- Increasing only the prime in B*q^e eventually reaches every digit window
in every integer base, for fixed B and positive e. -/
theorem of_theta (theta : ∀ᶠ z : ℝ in atTop,
    |Chebyshev.theta z-z| < (1/100:ℝ)*z/(Real.log z)^2)
    (b B e : ℕ) (hb : 2 ≤ b) (hB : 0 < B) (he : 0 < e) :
    ∀ᶠ d : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ B.Coprime q ∧
      b^(d-1) ≤ B*q^e ∧ B*q^e < b^d := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp theta
  obtain ⟨T,hT⟩ := exists_nat_ge (max (max Z (B:ℝ)) (Real.exp e))
  have hpow (j : ℕ) : j+1 ≤ b^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih hb
      omega
  filter_upwards [eventually_ge_atTop (B*(T+1)^e+1)] with d hd
  let L : ℝ := (b:ℝ)^(d-1)
  let x : ℝ := (L/(B:ℝ)) ^ (1/(e:ℝ))
  have hbr : (0:ℝ) < B := by exact_mod_cast hB
  have her : (0:ℝ) < e := by exact_mod_cast he
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  have hr := div_pos hL hbr
  have hx := Real.rpow_pos_of_pos hr (1/(e:ℝ))
  change 0 < x at hx
  have hroot : x^e = L/(B:ℝ) := by
    rw [← Real.rpow_natCast]
    dsimp only [x]
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel her.ne', Real.rpow_one]
  have hBx : (B:ℝ)*x^e = L := by rw [hroot]; field_simp
  have hn : B*(T+1)^e ≤ b^(d-1) := by have := hpow (d-1); omega
  have hlarge : (T:ℝ) < x := by
    by_contra! h
    have hlt : x < (T:ℝ)+1 := by linarith
    have hpow' : x^e < ((T:ℝ)+1)^e := by gcongr
    have hl := mul_lt_mul_of_pos_left hpow' hbr
    rw [hBx] at hl
    have hl' : (B:ℝ)*((T:ℝ)+1)^e ≤ L := by dsimp only [L]; exact_mod_cast hn
    linarith
  have hcut := hT.trans_lt hlarge
  have hex := (le_max_right _ _).trans_lt hcut
  have hlog : (e:ℝ) < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hex
  have hlpos : 0 < Real.log x := her.trans hlog
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
  obtain ⟨q,hq,hxq,hupper⟩ := DusartAnalytic.prime_interval_of_theta_error x hx (by linarith) (by
    intro z hz
    apply (hZ z (((le_max_left Z (B:ℝ)).trans (le_max_left _ _)).trans (hcut.le.trans hz))).le.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by norm_num) (hx.le.trans hz))
  have hBq : B < q := by
    exact_mod_cast ((le_max_right Z (B:ℝ)).trans (le_max_left _ _)).trans_lt (hcut.trans hxq)
  have hcp := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hB hBq)).symm
  let u := 1/(25*(Real.log x)^2)
  have hratio : (q:ℝ)/x ≤ 1+u := (div_le_iff₀ hx).mpr (by simpa [u,mul_comm x] using hupper)
  have heU : (e:ℝ)*u < Real.log 2 := by
    have half : (e:ℝ)*u < 1/2 := by
      dsimp [u]
      rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 25*(Real.log x)^2)]
      nlinarith [sq_nonneg (Real.log x-1)]
    linarith [Real.log_two_gt_d9]
  have hlim : ((q:ℝ)/x)^e < b := calc
    _ ≤ (Real.exp u)^e := pow_le_pow_left₀ (by positivity)
      (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp u)) _
    _ = Real.exp ((e:ℝ)*u) := (Real.exp_nat_mul u e).symm
    _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr heU
    _ = 2 := Real.exp_log (by norm_num)
    _ ≤ b := by exact_mod_cast hb
  refine ⟨q,hq,hcp,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxq.le e) hbr.le
    rw [hBx] at h
    dsimp only [L] at h
    exact_mod_cast h
  · rw [div_pow,div_lt_iff₀ (pow_pos hx _)] at hlim
    have h := mul_lt_mul_of_pos_left hlim hbr
    have hscale : (B:ℝ)*((b:ℝ)*x^e) = (b:ℝ)^d := by
      rw [show (B:ℝ)*((b:ℝ)*x^e) = ((B:ℝ)*x^e)*b by ring,hBx]
      dsimp only [L]
      rw [← pow_succ, show d-1+1 = d by omega]
    rw [hscale] at h
    exact_mod_cast h

end PrimePlacement
#print axioms PrimePlacement.of_theta
