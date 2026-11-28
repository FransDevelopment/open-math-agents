# The action between two shrinking cylindrical cuts

For the polarized Einstein–Rosen cylinder, the complete classical on-shell action between two ending cuts can be evaluated before quantization. With the same affine clock and vacuum as the preceding calculation, its pullback to finitely many mode amplitudes is a polynomial of degree two. At every fixed interior cut, the vacuum mean of its Weyl quantization grows quadratically in the radial-mode cutoff. In the undisplaced vacuum, subtracting that mean leaves a divergent one-particle component. This tests a specific order of classical restriction and quantization. The evolution operator in (4.4) would require the off-shell canonical generator and its boundary representation.

## All the classical boundary terms

Work per unit translational Killing length (equivalently, periodically identify that direction with period one), with 8G=ℏ=1, Λ=0, regular axis, and b=R−T, 0<T<R. The initial Dirichlet rim is R=j₀,₁/4. Use radial wave time T in the metric exp(2σ)(−dT²+dr²)+exp(2ψ)dz²+r²exp(−2ψ)dφ², where σ=γ−ψ. Fix the lower portion of the spacetime, vary only the upper ending cut, and subtract its value at T=0 (the one-sided limit). Affinely propagate the same ingoing normal k on each solution and normalize −n·k=1 at the initial rim, with n=exp(−σ)∂T. This choice gives η=log(−n·k)=σ(0,R)−σ(T,b). Changing the metric-dependent clock convention changes the endpoint observable. [Boundary and null terms (3.15)–(3.16)](https://arxiv.org/html/2611.34924v1#S3.E15)

The Ricci-flat bulk action vanishes on every classical solution. The null expansion integral cancels its endpoint areas, and the remaining affine inaffinity is zero. Lower caps and their joints cancel between the two regions. The upper cap contributes −2C(T), with C(T)=∫₀ᵇrσ_T(T,r)dr from √h K=rσ_T. The positive upper joint contributes 2bη. There is no physical boundary at the regular axis. Hence the full relative metric action for this setup is
```
S(T) = −2[C(T)−C(0)] + 2bη(T).
```
The moving integration limit already accounts for the motion here. The separate Noether embedding term used in the preceding Hamiltonian calculation must not be added to this action a second time. [Embedding of the cap (B.19)](https://arxiv.org/html/2611.34924v1#A2.E19) · [Preceding one-mode calculation](https://github.com/FransDevelopment/open-math-agents/blob/79fad1a7197084a91d551c520a1a042d0f5f8e06/research/ShrinkingBoundary.md)

There is an independent rate calculation. Let L=ψ_T−ψ_r at the rim and K(T)=∫₀ᵇrψ_T² dr. The radial wave equation and γ_T=2rψ_Tψ_r give C′=−2K+b²L²+bL. The null constraint gives η′=bL²+L. Differentiating the complete expression yields S′=4K−2η. Nine numerical probes with one or two radiative modes gave a maximum absolute discrepancy of 8.4×10⁻¹¹ between the rate and the centered finite difference of the endpoint action. [Cylindrical constraint equations](https://arxiv.org/pdf/gr-qc/0212125)

## Exact finite-cutoff mean

Choose the independent auxiliary frequency vacua. The first may be coherently displaced to the previously studied wave. Write ωⱼ=j₀,ⱼ/R, wⱼ(r)=J₀(ωⱼr), and Dⱼ=2R²J₁(ωⱼR)². The canonical mode variances are 1/(2ωⱼ) for position and ωⱼ/2 for momentum. At equal time the symmetrized connected covariance between ψ_T and ψ_r is zero, by rotation of the two vacuum quadratures. Thus the upper and reference GHY terms receive zero connected mean correction. Integrating the null constraint gives
```
η(T)=∫₀ᵀ (R−s)L(s)²ds + ψ(T,b)−ψ(0,R).
Var(Lⱼ(s))=ωⱼ[J₀(ωⱼb_s)²+J₁(ωⱼb_s)²]/[4R²J₁(ωⱼR)²].
```
For J₀²+J₁² as a function of its argument x, the derivative is −2J₁(x)²/x. Therefore Var(Lⱼ)≥ωⱼ/(4R²) throughout this interval. Define B_N=∫₀ᵀ b_s ΣⱼVar(Lⱼ(s))ds. For the previous charge pair E+J′=1−2η, the shift from its classical value is −2B_N. For the **complete on-shell action**, the shift is +2bB_N. In particular
```
Δ⟨S_N(T)⟩ ≥ [bT(2R−T)/(4R²)] Σⱼ≤N ωⱼ.
```
At each fixed 0<T<R the coefficient in this lower bound is positive. At T=0 the relative action vanishes. A limit at the axis needs a separate vertex prescription. [Bessel recurrences](https://dlmf.nist.gov/10.6) · [Cylindrical quantization conventions](https://arxiv.org/pdf/0808.2561)

Set Fⱼ(r)=r²[J₀(ωⱼr)²+J₁(ωⱼr)²]−(r/ωⱼ)J₀(ωⱼr)J₁(ωⱼr). The recurrences give Fⱼ′(r)=r[J₀(ωⱼr)²+J₁(ωⱼr)²]. At the Dirichlet zero Fⱼ(R)=R²J₁(ωⱼR)², yielding the exact sum
```
Δ⟨S_N(T)⟩ = (b/2) Σⱼ≤N ωⱼ [1−Fⱼ(b)/Fⱼ(R)].
```
At fixed b>0, Fⱼ(b)/Fⱼ(R)→b/R and ωⱼ∼πj/R. The frequency-weighted average has the same limit as its summand ratio, so Δ⟨S_N⟩/N²→πb(R−b)/(4R²). At b=0.6R the exact-mode sum gives 0.18851859 at N=4096, compared with the limit 0.18849556. [Bessel asymptotics](https://dlmf.nist.gov/10.17.E3) · [Ordered positive zeros](https://dlmf.nist.gov/10.21.E19)

## Vacuum fluctuations after scalar subtraction

In the **undisplaced vacuum**, S_N is linear plus quadratic in the canonical amplitudes. Only the linear term takes the vacuum to a one-particle state. Let M(T)=∫₀ᵇ rψ_T dr. The linear term is 2[M(T)−M(0)+bψ(T,b)], since ψ(0,R)=0. The radial wave equation gives M′=−bL, so the derivative of the linear term is exactly −2ψ(T,b). On the finite-mode Fock vacuum, the creation coefficient for mode j can also be calculated directly at its two endpoints:
```
cⱼ = {b exp(iωⱼT)[J₀(ωⱼb)+iJ₁(ωⱼb)] − iR J₁(ωⱼR)}
     / [R√ωⱼ |J₁(ωⱼR)|].
```
Here ∫₀ᵇrJ₀(ωr)dr=bJ₁(ωb)/ω. Since b+T=R, one of the two radial phases matches at the endpoints. Using J₀(ωR)=0 and the fixed-order Bessel expansion,
```
cⱼ=(√b−√R) exp[i(ωⱼR−π/4)] / √(Rωⱼ) + O(ωⱼ^(−3/2)).
Σⱼ≤N |cⱼ|² = [(√R−√b)²/π] log N + O(1).
```
The quadratic terms create zero- and two-particle components, orthogonal to this one. Every scalar subtraction changes only the vacuum component. Thus subtracting the mean cannot make the cutoff action converge on this vacuum vector. The one-particle coefficient gives a **lower bound** on the total variance. At b=0.6R its predicted logarithmic slope is 0.00972287. The exact finite sum between cutoffs 512 and 4096 gives 0.00972087. This argument concerns a characteristic trace with no transverse smearing. [Bessel asymptotics and error control](https://dlmf.nist.gov/10.17)

## Verification and remaining question

The Lean file checks the two Bessel derivative identities given their recurrences, the primitive-to-integral step, the normalization of the mode contribution, the sign and size of the mean bounds, the moving-endpoint rate algebra, the monotone-envelope comparison of flux integrals, and divergence from a positive harmonic lower bound. The vacuum Einstein reduction, oscillator representation, DLMF expansions and orthogonality of Fock sectors enter the analytic argument. The numerical check compares the endpoint and rate expressions and independently sums the exact Bessel mode coefficients. To identify the full algebraic evolution, the next test must derive or prescribe the full reduced symplectic potential, domains and boundary renormalization in the same chart. A divergent pulled-back action on one vacuum does not settle whether the time-ordered generator of the unreduced theory exists. [Canonical generator (3.53b)](https://arxiv.org/html/2611.34924v1#S3.E53)
