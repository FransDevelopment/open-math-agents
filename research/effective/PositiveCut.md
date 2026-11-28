# One-particle divergence of the paired charge at half radius

In the centered Dirichlet vacuum of the polarized cylindrical cap, the one-particle component of the paired geometric charge at b=R/2 has squared norm (πR)⁻¹ log N + O_R(1) when the first N radial modes are retained. The same result holds for the previously derived on-shell action rate. The two operators have identical complex one-particle amplitudes. The result concerns a specific common Fock embedding and Weyl prescription.

## Which operators are tested

Use the incoming cap b(t)=R−t, T=R/2, fixed Killing length, ℏ=8G=1, L=ψ_T−ψ_r evaluated at (t,b(t)), and nail down η(0)=0 as in the preceding derivation. Along the null ray η′=bL²+L and L=dψ(t,b(t))/dt. The selected embedding and joint contribution P=E+J′ equals 1−2η. For the on-shell action rate S′=4K−2η, K=∫₀ᵇ r ψ_T² dr. At any finite cutoff a linear field changes oscillator occupation parity; its square preserves it. Acting on the even vacuum, the squares in η and K therefore have zero one-particle projection. So do all scalar counterterms. The linear part of both operators telescopes to −2[ψ(T,R/2)−ψ(0,R)]. The second field vanishes at the initial Dirichlet wall. All these finite polynomials act on the finite-particle oscillator domain. [Joint convention (3.15)](https://arxiv.org/html/2611.34924v1#S3.E15) · [Embedding contribution (B.19)](https://arxiv.org/html/2611.34924v1#A2.E19) · [Derivation of the on-shell rate](https://github.com/FransDevelopment/open-math-agents/blob/0b7ed6393e342f08f0d9182ae9a41d28bcfcb186/research/CutAction.md) · [Canonical scalar-field normalization](https://arxiv.org/pdf/0808.2561)

## Mode amplitudes and coefficient

Write zⱼ for the j-th positive zero of J₀, j≥1, ωⱼ=zⱼ/R, and Dⱼ=2R²J₁(zⱼ)². The normalized real field mode is

    ψⱼ(t,r)= J₀(ωⱼr)[Qⱼ cos(ωⱼt)+Pⱼ sin(ωⱼt)/ωⱼ]/√Dⱼ.

With Q=(a+a†)/√(2ω), P=i√(ω/2)(a†−a), the creation coefficient is proportional to e^{+iωt}. Thus for the orthonormal mode |1ⱼ⟩ the amplitude and its squared modulus at half radius are

    cⱼ = −e^{iωⱼT} J₀(zⱼ/2) / (R√ωⱼ |J₁(zⱼ)|),
    Aⱼ = J₀(zⱼ/2)² / (R zⱼ J₁(zⱼ)²).

The endpoint zero is simple, so the denominator is nonzero. Number-state phases can vary with the radial eigenfunction sign convention; Aⱼ is invariant. The projection has squared norm Σⱼ≤N Aⱼ by orthogonality. [Bessel zeros](https://dlmf.nist.gov/10.21#i) · [Dirichlet normalization integral](https://dlmf.nist.gov/10.22.E37)

For fixed real order, the Hankel expansion and McMahon zero expansion give zⱼ=π(j−¼)+O(j⁻¹), J₁(zⱼ)²=2/(πzⱼ)[1+O(j⁻¹)], and J₀(zⱼ/2)²=4/(πzⱼ)[cos²(zⱼ/2−π/4)+O(j⁻¹)]. The derivative of cos² is bounded. Consequently

    Aⱼ = 2 wⱼ/(πR j) + O_R(j⁻²),
    w_odd=(2+√2)/4,   w_even=(2−√2)/4.

Indeed the limiting phase is πj/2−3π/8. Set c=1/(πR), w=w_odd and x=k+1. The two leading contributions for j=2k+1, 2k+2 add to c/x + cw/[x(2x−1)]. Choose one finite C covering all j in the individual O_R(j⁻²) bounds. For x≥1 each of the two errors is bounded by C/x². The paired error relative to c/x is bounded by 2(2C+c)[1/x−1/(x+1)]. Summing telescopes. For N=2M the squared norm is c H_M+O_R(1); adding one odd term changes the result by O_R(1/M). Since H_M=log M+O(1), the claimed log N coefficient follows. [Large-argument Hankel expansion](https://dlmf.nist.gov/10.17.E3) · [Positive-zero expansion](https://dlmf.nist.gov/10.21.E19)

## Domain and verification

Embed each finite vacuum into the common Fock space by tensoring the omitted modes with their vacua. The norm of either scalar-subtracted operator on that fixed vector dominates its one-particle projection and is unbounded. This rules out convergence in Hilbert norm on the centered vacuum along these cutoffs. The obstruction at an interior cut is compatible with P(0)=1. Other test-function smearings, operator domains and the other terms of the full off-shell canonical generator require their own analysis. [Canonical generator (3.53b)](https://arxiv.org/html/2611.34924v1#S3.E53)

PositiveCut.lean formalizes the pair identity, the explicit error bound from the two mode estimates, the uniform bounded difference after summation, and the resulting divergence. The Bessel asymptotics, quantization map and Fock projection enter from the analytic calculation above. The direct two-oscillator test integrates the quadratic and linear fields, forms both operators and compares their complex amplitudes to the closed formula. The maximum error for each was 2.12×10⁻¹⁵. For R=z₁/4 the increment from 4096 to 8192 modes divided by log 2 was 0.5294615872 versus the predicted 0.5294519349. [Lean statements](PositiveCut.lean) · [Numerical test](check_positive_cut.py)
